import Carpool.UpperUniform

noncomputable section
namespace Carpool
open Finset Real
variable {n : ℕ}
abbrev Pay (n : ℕ) := Past n → State n → ℕ → ℝ

/-- The one-step operator on all observables of the history. -/
def advance (A : Rule n) (f : Pay n) : Pay n := fun p x D =>
  avg fun i j =>
    let y := step A p x i j
    f ((i,j)::p) y (max D (height y))

def walk (A : Rule n) (t : ℕ) (f : Pay n) := (advance A)^[t] f [] 0 0

lemma last (A : Rule n) (t : ℕ) (f : Pay n) :
    walk A (t+1) f = walk A t (advance A f) := by
  rw [walk,Function.iterate_succ_apply]; rfl

lemma as_walk (A : Rule n) (T : ℕ) (f : ℕ → ℝ) :
    value T f A = walk A T (fun _ _ D => f D) := by
  have a : run A f T = (advance A)^[T] (fun _ _ D => f D) := by
    induction T with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply',← ih]
      rfl
  rw [value,a,walk]

variable {A : Rule n} {t : ℕ} {f g : Pay n}

lemma walk_mono (h : ∀ p x D, height x ≤ D → f p x D ≤ g p x D) :
    walk A t f ≤ walk A t g := by
  induction t generalizing f g with
  | zero => exact h [] 0 0 (height_le.mpr (by simp))
  | succ t ih =>
    rw [last,last]
    apply ih
    exact fun _ _ _ _ => avg_mono fun _ _ _ => h _ _ _ (le_max_right _ _)

lemma walk_const (hn : 2 ≤ n) (A : Rule n) (t : ℕ) (c : ℝ) :
    walk A t (fun _ _ _ => c) = c := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [last,show advance A (fun _ _ _ => c) = fun _ _ _ => c by
      funext p x D; exact avg_const hn c,ih]

lemma walk_add (A : Rule n) (t : ℕ) (f g : Pay n) :
    walk A t (fun p x D => f p x D + g p x D) = walk A t f + walk A t g := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih =>
    rw [last,last,last,← ih]
    congr 1
    funext p x D
    exact avg_add _ _

lemma walk_mul (A : Rule n) (t : ℕ) (c : ℝ) (f : Pay n) :
    walk A t (fun p x D => c*f p x D) = c*walk A t f := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih =>
    rw [last,last,← ih]
    congr 1
    funext p x D
    exact avg_mul _ _

def below (b : ℝ) (D : ℕ) : ℝ := if (D:ℝ) < b then 1 else 0

lemma earlier (hn : 2 ≤ n) (A : Rule n) {s t : ℕ} (h : s ≤ t) {b c : ℝ} (l : b ≤ c) :
    value t (below b) A ≤ value s (below c) A := by
  induction t,h using Nat.le_induction with
  | base =>
    rw [as_walk,as_walk]
    apply walk_mono
    intro _ _ D _
    unfold below
    split_ifs <;> first | norm_num; done | linarith
  | succ t _ ih =>
    refine le_trans ?_ ih
    rw [as_walk,as_walk,last]
    apply walk_mono
    intro p x D _
    apply avg_cap hn
    intro i j _
    dsimp only [below]
    split_ifs <;> first | norm_num; done | skip
    have a : (D:ℝ) ≤ ↑(max D (height (step A p x i j))) := by exact_mod_cast le_max_left _ _
    linarith

lemma lower_from_tail (hn : 2 ≤ n) {T : ℕ} {b δ : ℝ} (hp : 0 ≤ b)
    (small : δ ≤ 1/2) (bound : ∀ A : Rule n, value T (below (2*b)) A ≤ δ) :
    ∀ A : Rule n, b ≤ value T (fun D => (D:ℝ)) A ∧ value T (below b) A ≤ δ := by
  intro A
  constructor
  · have e : 2*b ≤ value T (fun D => (D:ℝ)) A + (2*b)*value T (below (2*b)) A := by
      rw [as_walk,as_walk,← walk_mul,← walk_add]
      apply le_trans (walk_const hn A T (2*b)).symm.le
      apply walk_mono
      intro p x D _
      simp only [below]
      split <;> linarith [Nat.cast_nonneg (α := ℝ) D]
    nlinarith only [e,mul_le_mul_of_nonneg_left ((bound A).trans small) (by positivity : 0 ≤ b)]
  exact (earlier hn A le_rfl (by linarith : b ≤ 2*b)).trans (bound A)

end Carpool
