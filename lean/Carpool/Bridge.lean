import Statement
import Carpool.Uniform

/-!
From ordered draws and deterministic rules to the unordered pairs and randomized rules of
`Statement`.
-/
noncomputable section
namespace Carpool
open Real Finset MeasureTheory
variable {n T : ℕ}

/-! ## Unordered pairs -/

def sorted (q : V n × V n) : V n × V n := (min q.1 q.2,max q.1 q.2)

/-- A rule for unordered pairs, used on ordered draws. -/
def ordered (A : RandomCarpool.Rule n) : Rule n := fun p x i j =>
  if i < j then A (p.map sorted) x i j else !A (p.map sorted) x j i

lemma avg_congr {f g : V n → V n → ℝ} (h : ∀ i j, i ≠ j → f i j = g i j) : avg f = avg g :=
  le_antisymm (avg_mono fun i j e => (h i j e).le) (avg_mono fun i j e => (h i j e).ge)

lemma meanPair_eq (f : V n → V n → ℝ) :
    RandomCarpool.meanPair f = avg (fun i j => f (min i j) (max i j)) := by
  let g := fun i j => if i < j then f i j else 0
  have e (i j : V n) :
      (if i = j then 0 else f (min i j) (max i j)) = g i j + g j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [g,h.ne,h,h.not_gt,min_eq_left h.le,max_eq_right h.le]
    · simp [g,h]
    simp [g,h.ne',h,h.not_gt,min_eq_right h.le,max_eq_left h.le]
  unfold avg
  simp only [e,sum_add_distrib]
  rw [sum_comm (f := fun i j => g j i)]
  change (∑ i, ∑ j, g i j) / _ = ((∑ i, ∑ j, g i j)+(∑ i, ∑ j, g i j)) / _
  rw [div_div_eq_mul_div]
  ring

lemma next_eq (A : RandomCarpool.Rule n) (p : Past n) (x : State n) {i j : V n} (h : i ≠ j) :
    RandomCarpool.next A (p.map sorted) x (min i j) (max i j) = step (ordered A) p x i j := by
  rcases lt_or_gt_of_ne h with l|l
  · rw [min_eq_left l.le,max_eq_right l.le]
    simp only [RandomCarpool.next,step,ordered,ite_eq_left l]
    rfl
  rw [min_eq_right l.le,max_eq_left l.le]
  simp only [RandomCarpool.next,step,ordered,ite_eq_right l.not_gt]
  cases A (p.map sorted) x j i <;> rfl

lemma meanFrom_eq (A : RandomCarpool.Rule n) (pay : ℕ → ℝ) (t : ℕ) (p : Past n) (x : State n)
    (D : ℕ) : RandomCarpool.meanFrom A pay t (p.map sorted) x D = run (ordered A) pay t p x D := by
  induction t generalizing p x D with
  | zero => rfl
  | succ t ih =>
    rw [RandomCarpool.meanFrom,meanPair_eq,run]
    apply avg_congr
    intro i j h
    dsimp only
    rw [next_eq A p x h,← ih]
    rfl

lemma meanPay_eq (A : RandomCarpool.Rule n) (pay : ℕ → ℝ) :
    RandomCarpool.meanPay A T pay = value T pay (ordered A) := meanFrom_eq A pay T [] 0 0

lemma ordered_greedy (tie : RandomCarpool.Rule n) :
    ordered (RandomCarpool.greedy tie) = greedy (ordered tie) := by
  funext p x i j
  unfold ordered RandomCarpool.greedy greedy
  rcases lt_trichotomy (x i) (x j) with h|h|h
  · simp [h.ne,h.ne',h,h.not_gt]
  · simp [h]
  · simp [h.ne,h.ne',h,h.not_gt]

/-! ## Private randomness -/

section
variable {Ω : Type} [MeasurableSpace Ω]

lemma meanFrom_measurable {A : Ω → RandomCarpool.Rule n}
    (h : ∀ p x i j, Measurable fun ω => A ω p x i j) (pay : ℕ → ℝ) (t : ℕ)
    (p : Past n) (x : State n) (D : ℕ) :
    Measurable fun ω => RandomCarpool.meanFrom (A ω) pay t p x D := by
  induction t generalizing p x D with
  | zero => exact measurable_const
  | succ t ih =>
    simp only [RandomCarpool.meanFrom,RandomCarpool.meanPair]
    refine Measurable.div_const (measurable_sum _ fun i _ => measurable_sum _ fun j _ => ?_) _
    split
    · have e (ω : Ω) : RandomCarpool.meanFrom (A ω) pay t ((i,j)::p)
          (RandomCarpool.next (A ω) p x i j)
          (max D (RandomCarpool.largest (RandomCarpool.next (A ω) p x i j))) =
          if A ω p x i j = true then RandomCarpool.meanFrom (A ω) pay t ((i,j)::p)
            (RandomCarpool.ride x i j) (max D (RandomCarpool.largest (RandomCarpool.ride x i j)))
          else RandomCarpool.meanFrom (A ω) pay t ((i,j)::p)
            (RandomCarpool.ride x j i) (max D (RandomCarpool.largest (RandomCarpool.ride x j i))) := by
        unfold RandomCarpool.next
        split <;> rfl
      simp only [e]
      exact Measurable.ite (h p x i j (measurableSet_singleton true)) (ih _ _ _) (ih _ _ _)
    · exact measurable_const

lemma meanFrom_bounded (pay : ℕ → ℝ) (t : ℕ) (p : Past n) (x : State n) (D : ℕ) :
    ∃ M, ∀ A : RandomCarpool.Rule n, |RandomCarpool.meanFrom A pay t p x D| ≤ M := by
  induction t generalizing p x D with
  | zero => exact ⟨|pay D|,fun _ => le_rfl⟩
  | succ t ih =>
    choose M hM using ih
    let y := fun i j => RandomCarpool.ride x i j
    let m := fun i j a b => |M ((i,j)::p) (y a b) (max D (RandomCarpool.largest (y a b)))|
    refine ⟨(∑ i, ∑ j, (m i j i j + m i j j i)) / |(n:ℝ)*(n-1)/2|,fun A => ?_⟩
    simp only [RandomCarpool.meanFrom,RandomCarpool.meanPair]
    rw [abs_div]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    have a := abs_nonneg (M ((i,j)::p) (y i j) (max D (RandomCarpool.largest (y i j))))
    have b := abs_nonneg (M ((i,j)::p) (y j i) (max D (RandomCarpool.largest (y j i))))
    split
    · unfold RandomCarpool.next
      split
      · exact ((hM _ _ _ A).trans (le_abs_self _)).trans (le_add_of_nonneg_right b)
      · exact ((hM _ _ _ A).trans (le_abs_self _)).trans (le_add_of_nonneg_left a)
    · rw [abs_zero]
      exact add_nonneg a b
end

variable (R : RandomCarpool.RandomRule n) {pay : ℕ → ℝ} {b : ℝ}

lemma mean_le (h : ∀ ω, RandomCarpool.meanPay (R.rule ω) T pay ≤ b) : R.mean T pay ≤ b := by
  let := R.events
  have := R.total
  obtain ⟨M,hM⟩ := meanFrom_bounded pay T [] (0 : State n) 0
  have i : Integrable (fun ω => RandomCarpool.meanPay (R.rule ω) T pay) R.P :=
    ⟨(meanFrom_measurable R.measurable pay T [] 0 0).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall fun ω => hM _)⟩
  have k := integral_mono i (integrable_const b) h
  simp only [integral_const,probReal_univ,one_smul] at k
  exact k

lemma le_mean (h : ∀ ω, b ≤ RandomCarpool.meanPay (R.rule ω) T pay) : b ≤ R.mean T pay := by
  let := R.events
  have := R.total
  obtain ⟨M,hM⟩ := meanFrom_bounded pay T [] (0 : State n) 0
  have i : Integrable (fun ω => RandomCarpool.meanPay (R.rule ω) T pay) R.P :=
    ⟨(meanFrom_measurable R.measurable pay T [] 0 0).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall fun ω => hM _)⟩
  have k := integral_mono (integrable_const b) i h
  simp only [integral_const,probReal_univ,one_smul] at k
  exact k

lemma upper {C q : ℝ} (h : UpperAt C q n T) : RandomCarpool.Upper C q n T := by
  intro R g
  constructor
  · apply mean_le
    intro ω
    obtain ⟨tie,e⟩ := g ω
    rw [e,meanPay_eq,ordered_greedy]
    exact (h _).1
  · apply mean_le
    intro ω
    obtain ⟨tie,e⟩ := g ω
    rw [e,meanPay_eq,ordered_greedy]
    convert (h (ordered tie)).2 using 2
    exact funext fun _ => if_congr Iff.rfl rfl rfl

lemma lower {c q : ℝ} (h : LowerAt c q n T) : RandomCarpool.Lower c q n T := by
  intro R
  constructor
  · apply le_mean
    intro ω
    rw [meanPay_eq]
    exact (h _).1
  · apply mean_le
    intro ω
    rw [meanPay_eq]
    convert (h (ordered (R.rule ω))).2 using 2
    exact funext fun _ => if_congr Iff.rfl rfl rfl

/-! ## The infimum -/

/-- A deterministic rule as a randomized one. -/
def pure (A : RandomCarpool.Rule n) : RandomCarpool.RandomRule n where
  Ω := Unit
  events := ⊤
  P := @Measure.dirac Unit ⊤ ()
  total := @Measure.dirac.isProbabilityMeasure Unit ⊤ ()
  rule := fun _ => A
  measurable := fun _ _ _ _ => @measurable_const _ _ _ ⊤ _

theorem squeeze {c C q r : ℝ} (u : RandomCarpool.Upper C q n T) (l : RandomCarpool.Lower c r n T) :
    c*RandomCarpool.scale n T ≤ RandomCarpool.optimum n T ∧
    RandomCarpool.optimum n T ≤ C*RandomCarpool.scale n T := by
  let G : RandomCarpool.RandomRule n := pure (RandomCarpool.greedy fun _ _ _ _ => true)
  have low : c*RandomCarpool.scale n T ∈
      lowerBounds (Set.range fun R : RandomCarpool.RandomRule n => R.expected T) := by
    rintro _ ⟨R,rfl⟩
    exact (l R).1
  exact ⟨le_csInf ⟨_,G,rfl⟩ low,
    (csInf_le ⟨_,low⟩ ⟨G,rfl⟩).trans (u G fun _ => ⟨_,rfl⟩).1⟩

end Carpool
