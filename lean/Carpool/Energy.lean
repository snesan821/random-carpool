import Carpool.Basic
import Carpool.Triple

noncomputable section
namespace Carpool
open Real Finset
variable {n : ℕ}

def over (j : ℕ) (x : ℤ) : ℝ := ((x.natAbs - j : ℕ) : ℝ)
def sqOver (j : ℕ) (x : ℤ) := over j x ^ 2
def energy (j : ℕ) (x : State n) := ∑ i, sqOver j (x i)
def mark (j : ℕ) (x : ℤ) : ℝ := if j ≤ x.natAbs then 1 else 0
def count (j : ℕ) (x : State n) := ∑ i, mark j (x i)
def slope (j : ℕ) (x : ℤ) := max 0 (2*x-2*j+1) - max 0 (-2*x-2*j-1)

lemma diff (j : ℕ) (x : ℤ) :
    sqOver j (x+1) - sqOver j x = (slope j x : ℝ) := by
  let a : ℤ := (x.natAbs - j : ℕ)
  let b : ℤ := ((x+1).natAbs - j : ℕ)
  have e : b^2 - a^2 = slope j x := by
    unfold slope
    dsimp [a,b]
    by_cases h : (j:ℤ) ≤ x
    · have eq : (((x+1).natAbs - j : ℕ) : ℤ) = ((x.natAbs - j : ℕ) : ℤ) + 1 := by omega
      rw [eq]
      ring_nf
      omega
    by_cases k : x < -(j:ℤ)
    · have eq : ((x.natAbs - j : ℕ) : ℤ) = (((x+1).natAbs - j : ℕ) : ℤ) + 1 := by omega
      rw [eq]
      ring_nf
      omega
    rw [show x.natAbs - j = 0 by omega, show (x+1).natAbs - j = 0 by omega]
    omega
  unfold sqOver over
  have z := congrArg (fun k : ℤ => (k : ℝ)) e
  simpa [a,b] using z

lemma pair_energy (j : ℕ) (x : State n) {i k : V n} (h : i ≠ k) :
    energy j (give x i k) - energy j x =
    ((slope j (x i) - slope j (x k-1) : ℤ) : ℝ) := by
  unfold energy
  rw [give_swap x h,Int.cast_sub,← diff,← diff,sub_add_cancel]
  ring

lemma step_energy (A : Rule n) (p : Past n) (x : State n) (j : ℕ)
    {i k : V n} (h : i ≠ k) :
    let D := energy j (step (greedy A) p x i k) - energy j x
    D ≤ 2 ∧ ((x i).natAbs < j ∨ (x k).natAbs < j → D ≤ 0) ∧
    (j < (x i).natAbs → (x k).natAbs < j → D ≤ -1) := by
  dsimp only
  rcases oriented A p x i k with ⟨e,b⟩ | ⟨e,b⟩
  · rw [e,pair_energy j x h]
    unfold slope
    norm_cast
    omega
  · rw [e,pair_energy j x h.symm]
    unfold slope
    norm_cast
    omega

lemma count_nn (j : ℕ) (x : State n) : 0 ≤ count j x :=
  sum_nonneg fun _ _ => by unfold mark; split <;> norm_num

lemma energy_count (j : ℕ) (x : State n) :
    count (j+1) x ≤ energy j x := by
  refine sum_le_sum fun i _ => ?_
  unfold mark sqOver over
  split
  · exact one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ (x i).natAbs - j))
  positivity

lemma count_energy (j R : ℕ) (x : State n) (h : height x ≤ R) :
    energy j x ≤ (R:ℝ)^2 * count (j+1) x := by
  unfold energy count
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  unfold mark sqOver over
  have := height_le.mp h i
  split
  · rw [mul_one]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega :
      (x i).natAbs - j ≤ R)) _
  simp [show (x i).natAbs - j = 0 by omega]

lemma tally (u v : V n → ℝ) (c : ℝ) :
    (∑ i, ∑ k, (c*u i*u k - v i*(1-u k)/4)) =
      c*(∑ i, u i)^2 - (∑ i, v i)*((n:ℝ)-(∑ i, u i))/4 := by
  simp only [sum_sub_distrib,div_eq_mul_inv, ← mul_sum, ← sum_mul, sum_const, card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one]
  ring

/-- The same quadratic test handles population thinning and the final excursion. -/
lemma energy_drift (hn : 2 ≤ n) (A : Rule n) (p : Past n) (x : State n) (j R : ℕ)
    (h : height x ≤ R) {r c q : ℝ} (hr : 1/2 ≤ r) (hc : exp (2*r) ≤ c)
    (hq : count j x ≤ q) (half : q ≤ n/2)
    (big : 8*c*q^2*R^2 < (n:ℝ)*energy j x) :
    avg (fun i k => exp (r*(energy j (step (greedy A) p x i k)-energy j x))) ≤ 1 := by
  let u := fun i => mark j (x i)
  let v := fun i => mark (j+1) (x i)
  let G := fun i k => c*u i*u k - v i*(1-u k)/4
  have cp := (exp_pos _).le.trans hc
  rw [← sub_nonpos, ← avg_sub_one hn]
  refine le_trans (b := avg G) (avg_mono ?_) (full_avg hn ?_ ?_)
  · intro i k ik
    obtain ⟨a,b,d⟩ := step_energy A p x j ik
    have z := exp_le_exp.mpr (mul_le_mul_of_nonneg_left a (by linarith : 0 ≤ r))
    rw [mul_comm r 2] at z
    have l := z.trans hc
    by_cases g : j ≤ (x i).natAbs
    · by_cases f : j ≤ (x k).natAbs
      · simp [G,u,v,mark,g,f]
        linarith
      have fk := lt_of_not_ge f
      by_cases gi : j < (x i).natAbs
      · simp [G,u,v,mark,f,gi]
        have ne := Orientation.negExp (r := 1/2) (x := r*(energy j
          (step (greedy A) p x i k)-energy j x)) (by norm_num) (by norm_num)
          (by nlinarith [d gi fk])
        unfold Orientation.excess at ne
        linarith
      simp [G,u,v,mark,f,gi]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ r) (b (.inr fk))
    simp [G,u,v,mark,g,show ¬ j < (x i).natAbs by omega]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ r) (b (.inl (lt_of_not_ge g)))
  · intro i
    by_cases t : j ≤ (x i).natAbs
    · simp [G,u,v,mark,t,cp]
    simp [G,u,v,mark,t,show ¬ j < (x i).natAbs by omega]
  · unfold G
    rw [tally,zero_mul]
    change c * count j x ^ 2 - count (j+1) x * ((n:ℝ) - count j x)/4 ≤ 0
    have z := big.trans_le (mul_le_mul_of_nonneg_left (count_energy j R x h) (by positivity))
    have e : 8*c*q^2 < n*count (j+1) x := by
      by_contra! hh
      nlinarith only [z, mul_le_mul_of_nonneg_right hh (sq_nonneg (R:ℝ))]
    have s := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (count_nn j x) hq 2) cp
    nlinarith only [e,s,mul_le_mul_of_nonneg_right (hq.trans half) (count_nn (j+1) x)]

end Carpool
