import Carpool.Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace Carpool
open Finset Real
variable {n : ℕ} {f g : V n → V n → ℝ}

lemma avg_mono (h : ∀ i j, i ≠ j → f i j ≤ g i j) : avg f ≤ avg g := by
  by_cases hn : n = 0
  · simp [avg, hn]
  have hp : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  apply div_le_div_of_nonneg_right _ (mul_nonneg (by positivity) (by linarith))
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => by
    split
    · exact le_rfl
    · exact h i j (by assumption)

lemma avg_add (f g : V n → V n → ℝ) :
    avg (fun i j => f i j + g i j) = avg f + avg g := by
  simp only [avg, ← add_div, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split <;> simp

lemma avg_mul (c : ℝ) (f : V n → V n → ℝ) :
    avg (fun i j => c * f i j) = c * avg f := by
  simp only [avg, ← mul_div_assoc, mul_sum, mul_ite, mul_zero]

lemma avg_const (hn : 2 ≤ n) (c : ℝ) : avg (fun (_ _ : V n) => c) = c := by
  have hp : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have row (i : V n) : (∑ j : V n, if i = j then 0 else c) = (n:ℝ)*c-c := by
    have e (j : V n) : (if i = j then 0 else c) = c - (if i = j then c else 0) := by
      split <;> simp
    simp [e, sum_sub_distrib, V]
  unfold avg
  simp only [row, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  rw [div_eq_iff (mul_ne_zero (by linarith) (by linarith))]
  ring

lemma avg_cap (hn : 2 ≤ n) {c : ℝ} (h : ∀ i j, i ≠ j → f i j ≤ c) : avg f ≤ c :=
  (avg_mono (g := fun _ _ => c) h).trans_eq (avg_const hn _)

lemma avg_sub_one (hn : 2 ≤ n) (f : V n → V n → ℝ) :
    avg (fun i j => f i j - 1) = avg f - 1 := by
  simp only [sub_eq_add_neg, avg_add, avg_const hn]

lemma full_avg {c : ℝ} (hn : 2 ≤ n) (h : ∀ i, 0 ≤ f i i)
    (b : ∑ i, ∑ j, f i j ≤ c * ((n : ℝ)*(n-1))) : avg f ≤ c := by
  have hp : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [avg, div_le_iff₀ (mul_pos (by linarith : (0:ℝ)<n) (by linarith))]
  refine le_trans ?_ b
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => by
    split
    · subst j; exact h i
    · exact le_rfl

lemma oriented (A : Rule n) (p : Past n) (x : State n) (i j : V n) :
    (step (greedy A) p x i j = give x i j ∧ x i ≤ x j) ∨
    (step (greedy A) p x i j = give x j i ∧ x j ≤ x i) := by
  unfold step greedy
  split_ifs <;> simp_all; omega

lemma give_swap {G : ℤ → ℝ} (x : State n) {i j : V n} (h : i ≠ j) :
    (∑ v, G (give x i j v)) - ∑ v, G (x v) =
    G (x i+1) + G (x j-1) - G (x i) - G (x j) := by
  rw [← sum_sub_distrib]
  rw [← sum_erase_add univ _ (mem_univ i),
      ← sum_erase_add (univ.erase i) _ (mem_erase.mpr ⟨h.symm,mem_univ j⟩)]
  rw [sum_eq_zero (fun v hv => by
    simp only [mem_erase] at hv
    simp [give,hv.1,hv.2.1])]
  simp [give,h,h.symm]
  ring

lemma step_sum (A : Rule n) (p : Past n) (x : State n) (i j : V n) :
    ∑ v, step A p x i j v = ∑ v, x v := by
  unfold step
  split <;> simp [give,sum_sub_distrib,sum_add_distrib]

lemma height_le {x : State n} {r : ℕ} : height x ≤ r ↔ ∀ i, (x i).natAbs ≤ r :=
  by simp [height]
lemma le_height (x : State n) (i : V n) : (x i).natAbs ≤ height x :=
  height_le.mp le_rfl i

variable {E P Q : State n → Prop} {a b : ℝ}
/-- A stopped certificate can be added to the one paying for the stop. -/
def Stopped (P Q : State n → Prop) (a : ℝ) : Prop :=
  ∃ W : State n → ℝ, W 0 = 0 ∧ (∀ x, 0 ≤ W x) ∧ (∀ x, ¬ Q x → 1 ≤ W x) ∧
    ∀ (A : Rule n) p x, P x → Q x →
      avg (fun i j => W (step (greedy A) p x i j)) ≤ W x + a

lemma Stopped.extend (h : Stopped E P a) (k : Stopped (fun x => E x ∧ P x) Q b) :
    Stopped E (fun x => P x ∧ Q x) (a+b) := by
  obtain ⟨W,w0,wp,wh,wd⟩ := h
  obtain ⟨Y,y0,yp,yh,yd⟩ := k
  refine ⟨fun x => W x + Y x, by simp [w0,y0], fun x => add_nonneg (wp x) (yp x), ?_, ?_⟩
  · intro x h
    by_cases e : P x
    · exact (yh x (fun q => h ⟨e,q⟩)).trans (le_add_of_nonneg_left (wp x))
    exact (wh x e).trans (le_add_of_nonneg_right (yp x))
  intro A p x he hx
  rw [avg_add]
  linarith [wd A p x he hx.1,yd A p x ⟨he,hx.1⟩ hx.2]

/-- Each excursion contributes at most exp(-L) per step in expectation. -/
lemma exponential (hn : 2 ≤ n) (F : State n → ℝ) (B J H r L : ℝ)
    (hr : 0 ≤ r) (lo : F 0 ≤ B) (hi : B < H) (cost : L ≤ r*(H-B-J))
    (jump : ∀ (A : Rule n) p x, E x → ∀ i j, i ≠ j →
      F (step (greedy A) p x i j) ≤ F x + J)
    (drift : ∀ (A : Rule n) p x, E x → B < F x → F x < H →
      avg (fun i j => exp (r * (F (step (greedy A) p x i j)-F x))) ≤ 1) :
    Stopped E (fun x => F x < H) (exp (-L)) := by
  let W := fun x => if B < F x then exp (r*(F x-H)) else 0
  have cap (x) : W x ≤ exp (r*(F x-H)) := by unfold W; split <;> first | exact le_rfl | positivity
  refine ⟨W, by simp [W,not_lt.mpr lo], ?_, ?_, ?_⟩
  · intro x; unfold W; split <;> positivity
  · intro x hx
    have h := le_of_not_gt hx
    simp only [W, ite_eq_left (hi.trans_le h)]
    exact one_le_exp_iff.mpr (mul_nonneg hr (sub_nonneg.mpr h))
  intro A p x he hx
  by_cases h : B < F x
  · have d := drift A p x he h hx
    have z := mul_le_mul_of_nonneg_left d (exp_pos (r*(F x-H))).le
    rw [← avg_mul, mul_one] at z
    simp only [W, ite_eq_left h]
    refine le_trans ?_ (z.trans (le_add_of_nonneg_right (exp_pos _).le))
    apply avg_mono
    intro i j _
    refine (cap _).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring
  simp only [W, ite_eq_right h, zero_add]
  apply avg_cap hn
  intro i j ij
  refine (cap _).trans (exp_le_exp.mpr ?_)
  nlinarith [jump A p x he i j ij]

lemma Stopped.relax (hn : 2 ≤ n) (h : Stopped E P a) (pq : ∀ x, E x → P x → Q x)
    (ab : a ≤ b) (bp : 0 ≤ b) :
    Stopped E (fun x => E x → Q x) b := by
  obtain ⟨W,w0,wp,wh,wd⟩ := h
  refine ⟨fun x => min (W x) 1, by simp [w0], fun x => le_min (wp x) zero_le_one, ?_, ?_⟩
  · intro x hx
    exact le_min (wh x (fun h => hx fun he => pq x he h)) le_rfl
  intro A p x he _
  dsimp only
  by_cases lt : W x < 1
  · have hp : P x := by by_contra hn'; exact lt.not_ge (wh x hn')
    rw [min_eq_left lt.le]
    refine le_trans ?_ ((wd A p x he hp).trans (add_le_add_right ab _))
    exact avg_mono (fun _ _ _ => min_le_left _ _)
  rw [min_eq_right (le_of_not_gt lt)]
  exact avg_cap hn (fun _ _ _ => (min_le_right _ _).trans (le_add_of_nonneg_right bp))

end Carpool
