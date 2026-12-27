import Carpool.Upper
import Carpool.Potential

noncomputable section
namespace Carpool
open Finset Real Orientation
variable {n r : ℕ} {η : ℝ}

lemma d_clip (he : 0 ≤ η) (ht : η ≤ 1/8) (s : ℕ) :
    d η s ≤ (s:ℝ)*min (d η s) 1 := by
  induction s with
  | zero => simp [d]
  | succ s ih =>
    cases s with
    | zero => simp [d,show η ≤ 1 by linarith]
    | succ s =>
      have a : min (d η (s+1)) 1 ≤ min (d η (s+1+1)) 1 :=
        min_le_min (dMono he (Nat.le_succ _)) le_rfl
      have b := le_min (dNN he (s+1)) zero_le_one
      have z := mul_le_mul_of_nonneg_left a (by positivity : (0:ℝ) ≤ ↑(s+1+1:ℕ))
      nth_rw 1 [nextD η (show 0 < s+1 by omega)]
      push_cast at ih z ⊢
      linarith

lemma f_clip (he : 0 ≤ η) (ht : η ≤ 1/8) (s : ℕ) :
    f η s ≤ (s:ℝ)^2*min (d η s) 1 := by
  have h : f η s ≤ s*d η s := by
    induction s with
    | zero => simp [f]
    | succ s ih =>
      rw [f,Nat.cast_succ]
      linarith [mul_le_mul_of_nonneg_left (dMono he (Nat.le_succ s))
        (by positivity : (0:ℝ) ≤ s)]
  exact h.trans (by rw [sq,mul_assoc]; gcongr; exact d_clip he ht s)

lemma f_nn (he : 0 ≤ η) (s : ℕ) : 0 ≤ f η s := by
  induction s with
  | zero => exact le_rfl
  | succ s ih => exact add_nonneg ih (dNN he _)

def seed (r : ℕ) := exp (-(r:ℝ)/256)

lemma saturated (hr : 2 ≤ r) : 1 ≤ d (seed r) r := by
  have ep : 0 ≤ seed r := (exp_pos _).le
  by_contra! h
  have a (s : ℕ) (hs : s+1 ≤ r) :
      exp ((s:ℝ)/128)*seed r ≤ d (seed r) (s+1) := by
    induction s with
    | zero => simp [d]
    | succ s ih =>
      have top := (dMono ep (show s+1 ≤ r by omega)).trans h.le
      have b : exp (1/128) ≤ 1 + 1/64 := by
        have z := posExp (x := 1/128) (by norm_num) (by norm_num)
        unfold excess at z
        linarith
      rw [nextD _ (Nat.succ_pos s),min_eq_left top,Nat.cast_succ,add_div,exp_add,
        mul_right_comm]
      exact (mul_le_mul (ih (by omega)) b (exp_pos _).le (dNN ep _)).trans (by linarith)
  have e := a (r-1) (by omega)
  rw [Nat.sub_add_cancel (by omega),seed,← exp_add,Nat.cast_sub (by omega),
    Nat.cast_one] at e
  have rr : (2:ℝ) ≤ r := by exact_mod_cast hr
  exact h.not_ge ((one_le_exp_iff.mpr (by linarith)).trans e)

lemma f_quad (hr : 2 ≤ r) {s : ℕ} (hs : r ≤ s) :
    ((s:ℝ)-r)^2 ≤ 128*f (seed r) s := by
  have ep : 0 ≤ seed r := (exp_pos _).le
  have sl (k : ℕ) (hk : r ≤ k) : 1+((k:ℝ)-r)/64 ≤ d (seed r) k := by
    induction k, hk using Nat.le_induction with
    | base => simpa using saturated hr
    | succ k hk ih =>
      rw [nextD _ (by omega : 0 < k),min_eq_right ((saturated hr).trans (dMono ep hk)),
        Nat.cast_succ]
      linarith
  induction s, hs using Nat.le_induction with
  | base => simp [f_nn ep]
  | succ k hk ih =>
    rw [f,Nat.cast_succ]
    have b := sl (k+1) (by omega)
    rw [Nat.cast_succ] at b
    nlinarith

lemma support_line (hr : 2 ≤ r) (z y : ℤ) :
    sqOver r z ≤ 128 * f (seed r) (Orientation.dist z y) +
      (if 0 ≤ z then 2 * over r z else -2 * over r z) * (y:ℝ) := by
  let s := Orientation.dist z y
  have h (u : ℝ) (a : over r z ≤ (s:ℝ)-r+u) :
      sqOver r z ≤ 128*f (seed r) s + 2 * over r z * u := by
    have wp : 0 ≤ over r z := by unfold over; positivity
    unfold sqOver
    by_cases b : r ≤ s
    · nlinarith [f_quad hr b,sq_nonneg ((s:ℝ)-r-over r z)]
    have sb : (s:ℝ) ≤ r := by exact_mod_cast (by omega : s ≤ r)
    nlinarith [f_nn (η := seed r) (exp_pos _).le s]
  by_cases z0 : z.natAbs ≤ r
  · simpa [sqOver,over,Nat.sub_eq_zero_of_le z0] using
      (mul_nonneg (show (0:ℝ) ≤ 128 by norm_num) (f_nn (η := seed r) (exp_pos _).le s))
  split
  · apply h
    unfold over
    exact_mod_cast (by unfold s Orientation.dist; omega :
      ((z.natAbs-r:ℕ):ℤ) ≤ (s:ℤ)-r+y)
  · have e := h (-(y:ℝ)) (by
      unfold over
      exact_mod_cast (by unfold s Orientation.dist; omega :
        ((z.natAbs-r:ℕ):ℤ) ≤ (s:ℤ)-r+ -y))
    dsimp [s] at e
    linarith

lemma absolute_energy (hn : 2 ≤ n) (hr : 2 ≤ r) {x : State n} (hz : ∑ i, x i = 0) :
    energy r x ≤ 256*potential (seed r) x := by
  have row (i : V n) : (n:ℝ)*sqOver r (x i) ≤
      128 * ∑ j, f (seed r) (Orientation.dist (x i) (x j)) := by
    have h := sum_le_sum (s := univ) (fun j _ => support_line hr (x i) (x j))
    have a : ∑ j, (x j:ℝ) = 0 := by exact_mod_cast hz
    simpa only [sum_add_distrib,← mul_sum,a,mul_zero,add_zero,sum_const,nsmul_eq_mul,
      card_univ,Fintype.card_fin] using h
  have tot := sum_le_sum (s := univ) (fun i _ => row i)
  simp only [← mul_sum] at tot
  unfold energy potential
  have : 0 < n := by omega
  rw [Fintype.card_fin,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith

end Carpool
