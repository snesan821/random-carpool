import Carpool.Forcing

noncomputable section
namespace Carpool
open Real Filter

def blocks (n T : ℕ) := ⌊root n T / 4⌋₊

lemma cube_tail {n T : ℕ} {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/100)
    (hn : 2 ≤ n) (hx : 32 ≤ log n) (ht : n ≤ T) (top : Within a n T) (A : Rule n) :
    value T (below (blocks n T)) A ≤ 1/(n:ℝ) := by
  have np : (2:ℝ) ≤ n := by exact_mod_cast hn
  have tp : (n:ℝ) ≤ T := by exact_mod_cast ht
  have rc := root_cube (by linarith : 1 ≤ log n) ht
  obtain ⟨p,_,up⟩ := scale_bounds ha ha' (by linarith) ht top
  have b : (blocks n T : ℝ) ≤ root n T / 4 := Nat.floor_le (by linarith [rc.1])
  have z : exp ((1-20*a)*log n) ≤ n := by
    rw [← le_log_iff_exp_le (by linarith : (0:ℝ) < n)]
    nlinarith
  change log (log n) + root n T ≤ _ at up
  have fit : 2*blocks n T ≤ n := by
    exact_mod_cast (by linarith : 2*(blocks n T:ℝ) ≤ n)
  apply (survive hn fit T A).trans
  have l := log_le_log (by linarith : 0 < (n:ℝ)) tp
  have w : 2*log n ≤ exp (log T/2) := by
    refine le_trans ?_ (exp_le_exp.mpr (by linarith : log n/2 ≤ log T/2))
    rw [show log n/2 = log n/4+log n/4 by ring,exp_add]
    nlinarith [add_one_le_exp (log n/4)]
  have c : exp (log T/2) ≤ (T:ℝ)*chance n (blocks n T) := by
    unfold chance
    conv_rhs => lhs; rw [← exp_log (by linarith : 0 < (T:ℝ))]
    rw [← exp_add,exp_le_exp]
    have d := pow_le_pow_left₀ (Nat.cast_nonneg _) b 3
    nlinarith only [rc.2,mul_le_mul_of_nonneg_right d (by linarith : 0 ≤ log n),hx,l]
  have e : exp (-(T:ℝ)*chance n (blocks n T)) ≤ exp (-(log n+log n)) :=
    exp_le_exp.mpr (by linarith [w.trans c])
  rw [exp_neg,exp_add,exp_log (by linarith : 0 < (n:ℝ))] at e
  refine (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have : (0:ℝ) < n := by linarith
  field_simp
  linarith

end Carpool
