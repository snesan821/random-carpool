import Carpool.Average

noncomputable section
namespace Orientation
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {η : ℝ}

def potential (η : ℝ) (x : V → ℤ) :=
  (∑ i, ∑ j, f η (dist (x i) (x j))) / (2 * (Fintype.card V : ℝ))

def greedy (x : V → ℤ) (i j k : V) :=
  if i=j then x k else if k=i then (if x i ≤ x j then x i+1 else x i-1)
  else if k=j then (if x i ≤ x j then x j-1 else x j+1) else x k

omit [Fintype V] in
lemma splitTwo (i j : V) [Fintype V] (h : i ≠ j) (g : V → ℝ) :
    ∑ k, g k = (∑ k ∈ rest i j, g k) + g j + g i := by
  rw [← sum_erase_add univ g (mem_univ i), ← sum_erase_add (univ.erase i) g
    (mem_erase.mpr ⟨h.symm,mem_univ j⟩)]
  rfl

lemma localChange (x : V → ℤ) (i j : V) :
    potential η (greedy x i j) - potential η x = inc η x i j := by
  by_cases h : i=j
  · rw [show greedy x i j = x by funext k; simp [greedy,h]]
    simp [h,inc]
  let y := greedy x i j
  let D := fun a b => f η (dist (y a) (y b)) - f η (dist (x a) (x b))
  have outside (k : V) (hk : k ∈ rest i j) : y k = x k := by
    simp only [rest,mem_erase] at hk
    simp [y,greedy,h,hk.1,hk.2.1]
  have sym (k l : V) : D k l = D l k := by
    unfold D
    rw [show dist (y k) (y l) = dist (y l) (y k) by unfold dist; omega,
        show dist (x k) (x l) = dist (x l) (x k) by unfold dist; omega]
  have diag (k : V) : D k k = 0 := by simp [D,dist]
  have pair : D i j = own η (x i) (x j) := by
    by_cases g : x i ≤ x j
    · simp [D,y,greedy,h, Ne.symm h,g,own]
    · simp only [D,y,greedy,h,Ne.symm h,g,own,ite_true,ite_false]
      congr 2
      unfold dist
      omega
  have other (k : V) (hk : k ∈ rest i j) :
      D i k + D j k = motion η (x i) (x j) (x k) := by
    unfold D
    rw [outside k hk]
    by_cases g : x i ≤ x j
    · simp [y,greedy,h, Ne.symm h,g,motion]
    · have gl := le_of_not_ge g
      simp [y,greedy,h, Ne.symm h,g,motion,min_eq_right gl,max_eq_left gl]
      ring
  have double : (∑ k, ∑ l, D k l) =
      2 * (own η (x i) (x j) + ∑ k ∈ rest i j, motion η (x i) (x j) (x k)) := by
    rw [splitTwo i j h]
    have third : (∑ k ∈ rest i j, ∑ l, D k l) =
        ∑ k ∈ rest i j, motion η (x i) (x j) (x k) := by
      apply sum_congr rfl
      intro k hk
      rw [splitTwo i j h, sum_eq_zero (fun l hl => by simp [D,outside k hk,outside l hl]),
        zero_add,sym k j,sym k i,add_comm,other k hk]
    rw [third,splitTwo i j h (D j),splitTwo i j h (D i),diag i,diag j,sym j i,pair]
    have outsideSum := sum_congr (s₁ := rest i j) rfl other
    rw [sum_add_distrib] at outsideSum
    linarith
  unfold potential
  rw [← sub_div, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  rw [inc,ite_eq_right h]
  change (∑ k, ∑ l, D k l) / _ = _
  rw [double]
  ring

/-- Expected excess for a uniform ordered pair of distinct vertices.
The diagonal adds zero. The slope sum is also ordered, hence 48 instead of 24. -/
theorem drift (he : 0 ≤ η) (ht : η ≤ 1/8) (hn : 6 ≤ Fintype.card V) (x : V → ℤ) :
    let n : ℝ := Fintype.card V
    (∑ i, ∑ j, excess (potential η (greedy x i j) - potential η x)) / (n*(n-1)) ≤
      6*η - (∑ i, ∑ j, gap η x i j) / (48*n^2) := by
  let n : ℝ := Fintype.card V
  have n6 : 6 ≤ n := by unfold n; exact_mod_cast hn
  have npos : 0 < n := by linarith
  let G := ∑ i, ∑ j, gap η x i j
  have g0 : 0 ≤ G :=
    sum_nonneg (fun i _ => sum_nonneg (fun j _ => le_min (dNN he _) zero_le_one))
  have b := average he ht x
  change n * _ ≤ 6*η*n^2 + 4*η*n^3 - (n-2)/24 * G at b
  dsimp only
  simp_rw [localChange]
  change _ / (n*(n-1)) ≤ 6*η - G/(48*n^2)
  rw [div_le_iff₀ (mul_pos npos (by linarith : 0 < n-1))]
  apply le_of_mul_le_mul_left _ npos
  apply b.trans
  have eq : n * ((6*η - G/(48*n^2)) * (n*(n-1))) =
      6*η*n^2*(n-1)-G*(n-1)/48 := by field_simp
  rw [eq]
  have a1 := mul_nonneg (mul_nonneg he (sq_nonneg n)) (show 0 ≤ n-6 by linarith)
  have a2 := mul_nonneg g0 (show 0 ≤ n-3 by linarith)
  linarith only [a1,a2]

end Orientation
