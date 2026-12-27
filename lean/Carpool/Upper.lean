import Carpool.Barrier

noncomputable section
namespace Carpool
open Finset Real
variable {n r : ℕ} {a : ℝ} {pay : ℕ → ℝ}

def Live (r : ℕ) (x : State n) := height x ≤ 8*r ∧ ∑ i, x i = 0

lemma deterministic (hn : 2 ≤ n) (A : Rule n)
    {b : ℝ} (hpay : ∀ d, d < n → pay d ≤ b)
    (t : ℕ) (p : Past n) (x : State n) (D : ℕ)
    (hx : Walls n n x) (hz : ∑ i, x i = 0) (hd : D < n) :
    run (greedy A) pay t p x D ≤ b := by
  induction t generalizing p x D with
  | zero => exact hpay _ hd
  | succ k ih =>
    rw [run]
    apply avg_cap hn
    intro i j _
    have next := walls_next A p i j hx (all_edge hz)
    exact ih _ _ _ next ((step_sum _ _ _ _ _).trans hz)
      (max_lt hd ((walls_height hn next).resolve_right (by omega)))

lemma safe_pay (hn : 2 ≤ n) (hr : 2 ≤ r) (A : Rule n) {b c : ℝ} (hc : 0 ≤ c)
    (hpay : ∀ d, d < n → pay d ≤ b+c) (good : ∀ d, d ≤ 8*r → pay d ≤ b)
    {P : State n → Prop} (h : Stopped (Live r) P a) (ha : 0 ≤ a)
    (test : ∀ x, Live r x → P x → energy (4*r) x ≤ (r:ℝ)^3) (T : ℕ) :
    value T pay (greedy A) ≤ b+c*(T*a) := by
  obtain ⟨W,w0,wp,wh,wd⟩ := h
  have go (t : ℕ) (p : Past n) (x : State n) (D : ℕ)
      (hx : Walls n n x) (hz : ∑ i, x i = 0) (hd : D < n)
      (hy : Walls r (8*r) x) (he : D ≤ 8*r) :
      run (greedy A) pay t p x D ≤ b+c*(W x+t*a) := by
    induction t generalizing p x D with
    | zero =>
      simp only [run,Nat.cast_zero,zero_mul,add_zero]
      exact (good D he).trans (le_add_of_nonneg_right (mul_nonneg hc (wp x)))
    | succ k ih =>
      by_cases ok : P x
      · have live : Live r x :=
          ⟨((walls_height hr hy).resolve_right (by omega)).le,hz⟩
        have drift := wd A p x live ok
        rw [run]
        refine le_trans (b := avg (fun i j =>
          b+c*(W (step (greedy A) p x i j)+(k:ℝ)*a))) (avg_mono ?_) ?_
        · intro i j _
          have next := walls_next A p i j hx (all_edge hz)
          have next' := walls_next A p i j hy (energy_edge r (test x live ok))
          exact ih _ _ _ next ((step_sum _ _ _ _ _).trans hz)
            (max_lt hd ((walls_height hn next).resolve_right (by omega))) next'
            (max_le he ((walls_height hr next').resolve_right (by omega)).le)
        rw [avg_add,avg_const hn,avg_mul,avg_add,avg_const hn,Nat.cast_succ]
        gcongr b+c*?_
        linarith
      refine (deterministic hn A hpay _ _ _ _ hx hz hd).trans ?_
      have ge : 1 ≤ W x + (↑(k+1:ℕ):ℝ)*a :=
        (wh x ok).trans (le_add_of_nonneg_right (by positivity))
      nlinarith only [mul_le_mul_of_nonneg_left ge hc]
  simpa [value,w0] using go T [] 0 0 (walls_zero le_rfl) (by simp)
    (by omega) (walls_zero (by omega)) (by omega)

theorem upper_from_energy (hn : 2 ≤ n) (hr : 2 ≤ r) {P : State n → Prop}
    (h : Stopped (Live r) P a) (ha : 0 ≤ a)
    (test : ∀ x, Live r x → P x → energy (4*r) x ≤ (r:ℝ)^3)
    {T : ℕ} {C δ : ℝ} (fail : T*a ≤ δ)
    (size : 8*(r:ℝ)+n*(T*a) ≤ C*scale n T) : UpperAt C δ n T := by
  intro A
  constructor
  · refine le_trans ?_ size
    exact safe_pay hn hr A (by positivity : (0:ℝ) ≤ n)
      (pay := fun d => (d:ℝ)) (b := 8*(r:ℝ))
      (fun d hd => by exact_mod_cast (by omega : d ≤ 8*r+n))
      (fun d hd => by exact_mod_cast hd) h ha test T
  · have z : 8*(r:ℝ) ≤ C*scale n T :=
      (le_add_of_nonneg_right (by positivity : 0 ≤ (n:ℝ)*(T*a))).trans size
    refine le_trans ?_ fail
    have ok (d : ℕ) (hd : d ≤ 8*r) :
        (if C * scale n T < (d:ℝ) then (1:ℝ) else 0) ≤ 0 := by
      rw [ite_eq_right (not_lt.mpr ((show (d:ℝ) ≤ 8*r by exact_mod_cast hd).trans z))]
    simpa only [zero_add,one_mul] using safe_pay hn hr A zero_le_one
      (pay := fun d => if C * scale n T < (d:ℝ) then 1 else 0)
      (fun _ _ => by split <;> norm_num) ok h ha test T

end Carpool
