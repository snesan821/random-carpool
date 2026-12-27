import Carpool.Scale

noncomputable section
namespace Carpool
open Real Filter
variable {n T : ℕ} {a : ℝ}

def radius (a : ℝ) (n T : ℕ) := ⌈factor a * scale n T⌉₊

lemma radius_bounds (ha : 0 < a) (ha' : a ≤ 1/100)
    (hx : 4 ≤ log n) (hT : n ≤ T) (top : Within a n T) :
    4 * log (log n) ≤ radius a n T ∧
    (radius a n T : ℝ) ≤ (factor a+1)*scale n T := by
  obtain ⟨p,s,_⟩ := scale_bounds ha ha' hx hT top
  have f : 4 ≤ factor a := by unfold factor; rw [le_div_iff₀ ha]; linarith
  have rc := root_cube (by linarith : 1 ≤ log n) hT
  constructor
  · apply le_trans _ (Nat.le_ceil _)
    have b : log (log n) ≤ scale n T := le_add_of_nonneg_right (by
      change 0 ≤ root n T; linarith [rc.1])
    exact mul_le_mul f b (by linarith) (by linarith)
  exact (Nat.ceil_lt_add_one (by nlinarith : 0 ≤ factor a * scale n T)).le.trans
    (by linarith)

lemma upper_uniform (ha : 0 < a) (ha' : a ≤ 1/100) :
    ∀ᶠ n : ℕ in atTop, ∀ T : ℕ, n ≤ T → Within a n T →
      UpperAt (8*(factor a+1)+1) (1/(n:ℝ)^2) n T := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 seed_event
  have big := log_grows.eventually (grows ha (10^12) 1)
  have wide := log_grows.eventually (grows (by linarith : 0 < 10*a)
    (10^12*(factor a+1)*2) 0)
  filter_upwards [eventually_ge_atTop 6,log_grows.eventually_ge_atTop 4,
    (tendsto_log_atTop.comp log_grows).eventually_ge_atTop R,big,wide]
      with n hn hx hR' hw hwide
  intro T ht top
  obtain ⟨p,s,u⟩ := scale_bounds ha ha' hx ht top
  obtain ⟨lo,hi⟩ := radius_bounds ha ha' hx ht top
  have np : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  change R ≤ log (log n) at hR'
  rw [pow_one] at hw
  rw [pow_zero,mul_one] at hwide
  have fp : 0 < factor a := by unfold factor; positivity
  have size : 10^12*(radius a n T : ℝ)*exp (a*log n)^10 ≤ n := by
    calc
      _ ≤ 10^12*((factor a+1)*(2*exp ((1-20*a)*log n)))*exp (a*log n)^10 := by
        have := hi.trans (mul_le_mul_of_nonneg_left u (by positivity))
        gcongr
      _ = 10^12*(factor a+1)*2 * exp ((1-20*a)*log n) * exp (a*log n)^10 := by ring
      _ ≤ exp (10*a*log n) * exp ((1-20*a)*log n) * exp (a*log n)^10 := by gcongr
      _ = n := by
        rw [← exp_nat_mul,← exp_add,← exp_add]
        push_cast
        convert exp_log np using 2
        ring
  have h : Params n (radius a n T) (exp (a*log n)) :=
    ⟨hn,by exact_mod_cast (by linarith : (2:ℝ) ≤ radius a n T),
     by linarith,size,by linarith,hR _ (by linarith),last_level hx lo⟩
  exact finite_upper h ht (time_budget ha (by linarith) hx ht (Nat.le_ceil _))
    (by linarith) le_rfl

end Carpool
