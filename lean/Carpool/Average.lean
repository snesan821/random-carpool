import Carpool.Drift
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Orientation
open Real Finset
variable {η : ℝ}

def own (η : ℝ) (x y : ℤ) :=
  f η (dist (min x y + 1) (max x y - 1)) - f η (dist x y)

lemma own_bound (he : 0 ≤ η) (ht : η ≤ 1/8) (x y : ℤ) :
    2 * excess (own η x y/2) ≤ 6*η := by
  by_cases h : x = y
  · subst y
    have hm : own η x x = η+(η+η/64) := by
      unfold own
      rw [min_self, max_self, show dist (x+1) (x-1) = 2 by unfold dist; omega,
        show dist x x = 0 by unfold dist; omega]
      change (0 + η + (η + min η 1/64)) - 0 = _
      rw [min_eq_left (by linarith : η ≤ 1)]
      ring
    rw [hm]
    linarith [posExp (x := (η+(η+η/64))/2) (by linarith) (by linarith)]
  · have hf : Monotone (f η) := by
      apply monotone_nat_of_le_succ
      intro n
      exact le_add_of_nonneg_right (dNN he (n+1))
    have ho : own η x y ≤ 0 := sub_nonpos.mpr (hf (by unfold dist; omega))
    linarith [zeroExp (show own η x y / 2 ≤ 0 by linarith)]

lemma tangent (x y : ℝ) : excess y + exp y * (x-y) ≤ excess x := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (x-y)) (exp_pos y).le
  rw [← exp_add, add_sub_cancel] at h
  unfold excess
  linarith

variable {V : Type} [Fintype V] [DecidableEq V]

def rest (i j : V) := (univ.erase i).erase j

lemma rest_size {i j : V} (h : i ≠ j) :
    ((rest i j).card : ℝ) + 2 = Fintype.card V := by
  have hi := card_erase_add_one (mem_univ i)
  have hj := card_erase_add_one (mem_erase.mpr ⟨h.symm, mem_univ j⟩)
  have hh : (rest i j).card + 2 = Fintype.card V := by
    rw [← card_univ]
    unfold rest
    omega
  exact_mod_cast hh

lemma jensen {i j : V} (h : i ≠ j) (w : ℝ) (v : V → ℝ) :
    (Fintype.card V : ℝ) * excess ((w + ∑ k ∈ rest i j, v k) / Fintype.card V) ≤
    2*excess (w/2) + ∑ k ∈ rest i j, excess (v k) := by
  let y := (w + ∑ k ∈ rest i j, v k) / (Fintype.card V : ℝ)
  have hs := rest_size h
  have hp : (0 : ℝ) < Fintype.card V := by rw [← hs]; positivity
  have eq : (Fintype.card V : ℝ) * y = w + ∑ k ∈ rest i j, v k := by
    unfold y
    field_simp
  have a := sum_le_sum (s := rest i j) (fun k _ => tangent (v k) y)
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul] at a
  change _ * excess y ≤ _
  rw [← hs] at eq ⊢
  linarith only [a, tangent (w/2) y, congrArg (fun t => exp y * t) eq]

def contrib (η : ℝ) (x : V → ℤ) (i j k : V) :=
  if k ∈ rest i j ∧ i ≠ j then excess (motion η (x i) (x j) (x k)) else 0

def gap (η : ℝ) (x : V → ℤ) (i j : V) := min (d η (dist (x i) (x j))) 1

def inc (η : ℝ) (x : V → ℤ) (i j : V) :=
  if i = j then (0 : ℝ) else
    (own η (x i) (x j) + ∑ k ∈ rest i j, motion η (x i) (x j) (x k)) / Fintype.card V

lemma add_thirds (x : V → ℤ) {i j : V} (h : i ≠ j) :
    ∑ k, contrib η x i j k = ∑ k ∈ rest i j, excess (motion η (x i) (x j) (x k)) := by
  simp only [contrib,h,ne_eq,not_false_eq_true,and_true]
  rw [← sum_filter]
  simp

lemma local_bound (he : 0 ≤ η) (ht : η ≤ 1/8) (x : V → ℤ) (i j : V) :
    (Fintype.card V : ℝ) * excess (inc η x i j) ≤ 6*η + ∑ k, contrib η x i j k := by
  by_cases h : i = j
  · subst j
    simp [inc, contrib, excess, he]
  rw [inc, ite_eq_right h, add_thirds x h]
  exact (jensen h (own η (x i) (x j)) (fun k => motion η (x i) (x j) (x k))).trans
    (add_le_add_left (own_bound he ht (x i) (x j)) _)

lemma across (he : 0 ≤ η) (ht : η ≤ 1/8) (x : V → ℤ) (i j : V) :
    (∑ k, (contrib η x i j k + contrib η x j k i + contrib η x k i j)) ≤
    (Fintype.card V : ℝ)*(12*η) - ((Fintype.card V : ℝ)-2) * (gap η x i j/8) := by
  by_cases h : i = j
  · subst j
    simp [contrib, rest, gap, dist, d]
    positivity
  have e : ∀ k, contrib η x i j k + contrib η x j k i + contrib η x k i j ≤
      12*η - (if k ∈ rest i j then gap η x i j/8 else 0) := by
    intro k
    by_cases a : k = i
    · subst k
      simp [contrib, rest, he]
    by_cases b : k = j
    · subst k
      simp [contrib, rest, he]
    simpa [contrib, rest, a,b,h,Ne.symm a,Ne.symm b,Ne.symm h,gap,tri] using triple he ht (x i) (x j) (x k)
  have le := sum_le_sum (s := univ) (fun k _ => e k)
  rw [sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul, card_univ] at le
  have eq : univ.filter (fun k => k ∈ rest i j) = rest i j := by simp
  rw [eq, sum_const, nsmul_eq_mul, show ((rest i j).card : ℝ) = Fintype.card V - 2 by
    linarith [rest_size h]] at le
  exact le

omit [DecidableEq V] in
lemma cyclic (g : V → V → V → ℝ) :
    ∑ i, ∑ j, ∑ k, g j k i = ∑ i, ∑ j, ∑ k, g i j k := by
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_comm)

/-- One step, summed over all ordered pairs. Self-pairs contribute zero.
`inc` expands the potential increment into the selected pair and all third vertices. -/
theorem average (he : 0 ≤ η) (ht : η ≤ 1/8) (x : V → ℤ) :
    let n : ℝ := Fintype.card V
    n * (∑ i, ∑ j, excess (inc η x i j)) ≤
      6*η*n^2 + 4*η*n^3 - (n-2)/24 * (∑ i, ∑ j, gap η x i j) := by
  have a := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => local_bound he ht x i j))
  simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at a
  have b := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => across he ht x i j))
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← mul_sum, div_eq_mul_inv, ← sum_mul] at b
  have rev := cyclic (fun i j k => contrib η x j k i)
  rw [rev, cyclic (contrib η x)] at b
  dsimp only
  linarith only [a,b]

end Orientation
