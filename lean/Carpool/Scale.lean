import Carpool.Finite

noncomputable section
namespace Carpool
open Real Filter
variable {n T : ℕ} {a : ℝ}

lemma grows (ha : 0 < a) (A : ℝ) (k : ℕ) :
    ∀ᶠ x : ℝ in atTop, A*x^k ≤ exp (a*x) := by
  have t : Tendsto (fun x : ℝ => a*x) atTop atTop := tendsto_id.const_mul_atTop ha
  filter_upwards [eventually_gt_atTop 0,
    t.eventually ((tendsto_exp_div_pow_atTop k).eventually_ge_atTop (A/a^k))] with x hx h
  change A / a^k ≤ exp (a*x)/(a*x)^k at h
  rw [mul_pow,div_le_div_iff₀ (by positivity) (by positivity)] at h
  apply le_of_mul_le_mul_right _ (pow_pos ha k)
  linarith

lemma log_grows : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

def root (n T : ℕ) := (log T / log n) ^ ((1:ℝ)/3)
def Within (a : ℝ) (n T : ℕ) := log T ≤ exp ((3-100*a)*log n)

lemma root_cube (hx : 1 ≤ log n) (hT : n ≤ T) :
    1 ≤ root n T ∧ root n T ^ 3 * log n = log T := by
  have nx : 0 < (n:ℝ) := by
    by_contra! h
    rw [show (n:ℝ) = 0 by linarith [Nat.cast_nonneg (α := ℝ) n],log_zero] at hx
    linarith
  have l := log_le_log nx (show (n:ℝ) ≤ T by exact_mod_cast hT)
  have e : 1 ≤ log T / log n := (one_le_div (by linarith)).mpr l
  unfold root
  constructor
  · exact one_le_rpow e (by norm_num)
  rw [one_div, show (3:ℝ) = ↑(3:ℕ) by norm_num,rpow_inv_natCast_pow
    (by linarith : 0 ≤ log T/log n) (by decide : (3:ℕ) ≠ 0),div_mul_cancel₀ _ (by linarith)]

lemma scale_bounds (ha : 0 < a) (ha' : a ≤ 1/100)
    (hx : 4 ≤ log n) (hT : n ≤ T) (top : Within a n T) :
    1 ≤ log (log n) ∧ 1 ≤ scale n T ∧
    scale n T ≤ 2 * exp ((1-20*a)*log n) := by
  have p := (le_log_iff_exp_le (by linarith : 0 < log n)).mpr (exp_one.trans hx)
  have rc := root_cube (by linarith : 1 ≤ log n) hT
  change 1 ≤ _ ∧ 1 ≤ log (log n)+root n T ∧ log (log n)+root n T ≤ _
  refine ⟨p, by linarith [rc.1], ?_⟩
  have up : root n T ≤ exp ((1-20*a)*log n) := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
    rw [← exp_nat_mul]
    refine le_trans (b := log T) ?_ (top.trans (exp_le_exp.mpr ?_))
    · rw [← rc.2]
      exact le_mul_of_one_le_right (by have := rc.1; exact pow_nonneg (by linarith) _) (by linarith)
    push_cast
    nlinarith
  have y : log (log n) ≤ exp ((1-20*a)*log n) := by
    have e : log (log n) ≤ log n/2 :=
      (log_le_iff_le_exp (by linarith : 0 < log n)).mpr (by
        have b := add_one_le_exp (log n/4)
        rw [show log n/2 = log n/4+log n/4 by ring,exp_add]
        nlinarith [sq_nonneg (log n/4-1)])
    exact e.trans ((show log n/2 ≤ (1-20*a)*log n+1 by nlinarith).trans (add_one_le_exp _))
  linarith

lemma seed_event : ∀ᶠ x : ℝ in atTop, x^4*exp (-x/256) ≤ 1/10^15 := by
  filter_upwards [grows (by norm_num : (0:ℝ)<1/256) (10^15) 4] with x h
  rw [neg_div,exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by norm_num)]
  rw [show x/256 = 1/256*x by ring]
  linarith

lemma last_level (hx : 4 ≤ log n) {r : ℕ} (h : 4*log (log n) ≤ r) :
    log n ≤ 2^r/2 := by
  have p := (le_log_iff_exp_le (by linarith : 0 < log n)).mpr (exp_one.trans hx)
  have a : log n*2 ≤ exp (r*(1/2:ℝ)) := by
    calc
      _ ≤ exp (log (log n)) * exp (log (log n)) := by
        rw [exp_log (by linarith : 0 < log n)]; nlinarith
      _ ≤ _ := by rw [← exp_add,exp_le_exp]; linarith
  rw [exp_nat_mul] at a
  exact (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    (a.trans (pow_le_pow_left₀ (exp_pos _).le exp_half _))

def factor (a : ℝ) := 16/a

lemma time_budget (ha : 0 < a) (ha' : a ≤ 1) (hx : 4 ≤ log n) (hT : n ≤ T)
    {r : ℕ} (lo : factor a * scale n T ≤ r) :
    log T + 3*log n ≤ log (exp (a*log n)) * (r:ℝ)^3/4 := by
  rw [log_exp]
  have rc := root_cube (by linarith : 1 ≤ log n) hT
  have p := (le_log_iff_exp_le (by linarith : 0 < log n)).mpr (exp_one.trans hx)
  unfold factor at lo
  change 16/a*(log (log n)+root n T) ≤ r at lo
  rw [div_mul_eq_mul_div,div_le_iff₀ ha] at lo
  have b : 16*root n T ≤ r*a := by linarith
  have l : root n T ≤ r := by

    nlinarith [rc.1,Nat.cast_nonneg (α := ℝ) r]
  have y := pow_le_pow_left₀ (by linarith [rc.1] : 0 ≤ root n T) l 2
  have z := mul_le_mul b y (sq_nonneg _) (by positivity)
  have t : log n ≤ log T := by
    rw [← rc.2]
    exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ rc.1)
  nlinarith only [t,rc.2,mul_le_mul_of_nonneg_right z (by linarith : 0 ≤ log n)]

end Carpool
