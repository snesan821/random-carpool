import Carpool.Ramp

noncomputable section
namespace Carpool
open Real Filter
variable {n : ℕ}

def layers (n : ℕ) := ⌊log (log n) / 16⌋₊
def weight (n j : ℕ) := exp (log n - 4^j * log (log n))

lemma valid_schedule :
    ∀ᶠ n : ℕ in atTop, Schedule n (layers n) (weight n) := by
  filter_upwards [eventually_ge_atTop 2,log_grows.eventually_ge_atTop (10^6),
    log_grows.eventually (grows (by norm_num : (0:ℝ) < 1/2) 4 2),
    (tendsto_log_atTop.comp log_grows).eventually
      (grows (by norm_num : (0:ℝ)<1/2) 2 1)] with n hn large fast faster
  let x := log n
  let y := log x
  let k := layers n
  change 10^6 ≤ x at large
  change 4*x^2 ≤ exp (1/2*x) at fast
  change 2*y^1 ≤ exp (1/2*y) at faster
  rw [pow_one] at faster
  have np : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have xp : 0 < x := by linarith
  have yp : 0 ≤ y := log_nonneg (by linarith : 1 ≤ x)
  have ex : exp x = n := exp_log np
  have ey : exp y = x := exp_log xp
  have yx : y ≤ x-1 := log_le_sub_one_of_pos xp
  have xn : x ≤ n-1 := log_le_sub_one_of_pos np
  have ky : (k:ℝ) ≤ y/16 := Nat.floor_le (by positivity)
  have kx : (k:ℝ)+1 ≤ x := by linarith
  have ahead : 4^k*y ≤ x/2 := by
    have b : (4:ℝ)^k ≤ exp (1/2*y) := by
      calc
        _ ≤ (exp 2)^k := by
          apply pow_le_pow_left₀ (by norm_num)
          rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
          nlinarith [add_one_le_exp 1]
        _ ≤ _ := by rw [← exp_nat_mul,exp_le_exp]; linarith
    have e : exp (1/2*y)*exp (1/2*y) = x := by rw [← exp_add,show 1/2*y+1/2*y=y by ring,ey]
    nlinarith only [e,mul_le_mul b faster (by positivity) (exp_pos _).le]
  have lower (j : ℕ) (hj : j ≤ k) : exp (1/2*x) ≤ weight n j := by
    have sub := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hj) yp
    change _ ≤ exp (x - 4^j*y)
    exact exp_le_exp.mpr (by linarith)
  change Schedule n k _
  constructor
  · exact hn
  · exact_mod_cast (by linarith : 4*(k:ℝ) ≤ n)
  · intro j; exact (exp_pos _).le
  · intro j
    change exp (x-4^j*y) ≤ n
    exact (exp_le_exp.mpr (sub_le_self _ (by positivity : 0 ≤ (4:ℝ)^j*y))).trans_eq ex
  · change exp (x-4^0*y)*(k+1) ≤ n
    rw [pow_zero,one_mul,exp_sub,ex,ey,div_mul_eq_mul_div,div_le_iff₀ xp]
    gcongr
  · intro j hj
    have b : 1 ≤ weight n (j+1) :=
      (one_le_exp_iff.mpr (by positivity : 0 ≤ 1/2*x)).trans (lower _ hj)
    have l : 10^6*((k:ℝ)+1) ≤ exp (2*(4^j*y)) := by
      calc
        _ ≤ x*x := mul_le_mul large kx (by positivity) xp.le
        _ = exp (y+y) := by rw [exp_add,ey]
        _ ≤ _ := exp_le_exp.mpr (by nlinarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := j)])
    calc
      _ ≤ 10^6*(n:ℝ)*(((k:ℝ)+1)*weight n (j+1)) := by
        gcongr
        linarith
      _ = (10^6*((k:ℝ)+1))*n*weight n (j+1) := by ring
      _ ≤ exp (2*(4^j*y))*exp x*weight n (j+1) := by rw [ex]; gcongr
      _ = weight n j ^ 2 := by
        change exp _ * exp x * exp (x-4^(j+1)*y) = exp (x-4^j*y)^2
        rw [← exp_add,← exp_add,sq,← exp_add]
        congr 1
        ring
  · have l : log (18*n) ≤ 2*x := by
      rw [log_mul (by norm_num) np.ne']
      change log 18 + x ≤ _
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 18)]
    refine le_trans ?_ (fast.trans (lower k le_rfl))
    change (k:ℝ)*log (18*n) + x ≤ _
    nlinarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg k)]

end Carpool
