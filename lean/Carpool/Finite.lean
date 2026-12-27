import Carpool.Population

noncomputable section
namespace Carpool
open Real Finset
variable {n r T : ℕ} {w L : ℝ}

structure Params (n r : ℕ) (w : ℝ) : Prop where
  hn : 6 ≤ n
  hr : 2 ≤ r
  large : 10^12 ≤ w
  wide : 10^12*(r:ℝ)*w^10 ≤ n
  logs : 256*log n ≤ w
  seedSmall : (r:ℝ)^4 * seed r ≤ 1/10^15
  deep : log n ≤ 2^r/2

lemma Params.few (h : Params n r w) (lp : 0 ≤ L) (lu : 1+L ≤ (r:ℝ)^3*w) :
    Stopped (Live r) (Few n r (4*r) ((r:ℝ)*w^4)) (((r:ℝ)+1)*exp (-L)) := by
  have wp : 1 ≤ w := by linarith [h.large]
  have rp : (2:ℝ) ≤ r := by exact_mod_cast h.hr
  have ep : 0 ≤ seed r := (exp_pos _).le
  have e : seed r ≤ 1/8 := by
    have l := one_le_pow₀ (show 1 ≤ (r:ℝ) by linarith) (n := 4)
    nlinarith only [h.seedSmall, mul_le_mul_of_nonneg_right l ep]
  apply population h.hn h.hr e lp
  by_cases big : w ≤ r
  · left
    have np : 0 < (n:ℝ) := by have := h.hn; exact_mod_cast (by omega : 0 < n)
    have v : (n:ℝ)*seed r ≤ 1 := by
      unfold seed
      rw [← exp_log np,← exp_add,exp_le_one_iff]
      linarith [h.logs]
    have z : 10^12*w ≤ w^4 := by
      have t : 10^12 ≤ w^3 := h.large.trans (le_self_pow₀ wp (by decide))
      nlinarith only [mul_le_mul_of_nonneg_right t (by linarith : 0 ≤ w)]
    have rz : (r:ℝ)^2 ≤ (r:ℝ)^3*w :=
      (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ r) (by decide : 2 ≤ 3)).trans
        (le_mul_of_one_le_right (by positivity) wp)
    unfold startCap threshold
    nlinarith only [rz,lu,mul_le_mul_of_nonneg_right v (sq_nonneg (r:ℝ)),
      mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ (r:ℝ)^3),sq_nonneg (r:ℝ)]
  right
  have rw' := le_of_not_ge big
  have p : 0 < w := by linarith
  refine ⟨?_,?_,?_⟩
  · have wide : 10^12*(r:ℝ)^5*w ≤ n := by
      refine le_trans ?_ h.wide
      calc
        _ = 10^12 * (r:ℝ) * ((r:ℝ)^4*w) := by ring
        _ ≤ 10^12 * (r:ℝ) * (w^4*w) := by gcongr
        _ ≤ _ := by rw [← pow_succ]; gcongr; norm_num
    have small := mul_le_mul_of_nonneg_left h.seedSmall (by positivity : 0 ≤ (n:ℝ))
    have s : startCap n r L * (4096*(r:ℝ)^2*2) ≤ n := by
      unfold startCap threshold
      nlinarith only [wide,small,mul_le_mul_of_nonneg_right lu (sq_nonneg (r:ℝ)),
        Nat.cast_nonneg (α := ℝ) n]
    unfold level
    rw [pow_zero,le_div_iff₀ (by positivity)]
    exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left exp_half
      (by positivity)) (by unfold startCap threshold; positivity)) s
  · have l : 4*(r:ℝ)^3*w ≤ r*w^4 := by
      have a : 4 ≤ w := by linarith [h.large]
      calc
        _ = (r:ℝ)*4*r^2*w := by ring
        _ ≤ (r:ℝ)*w*w^2*w := by gcongr
        _ = _ := by ring
    linarith
  · have u : (n:ℝ) ≤ exp (2^r/2) := by
      have := h.hn
      rw [← log_le_iff_le_exp (by exact_mod_cast (by omega : 0 < n))]
      exact h.deep
    have z : level n r r ≤ 1 := by
      unfold level
      rw [div_le_iff₀ (by positivity),one_mul]
      exact u.trans (le_mul_of_one_le_left (exp_pos _).le (by nlinarith))
    exact z.trans (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ wp))

lemma Params.final (h : Params n r w) (lp : 0 ≤ L) (lu : L ≤ log w * (r:ℝ)^3/4) :
    Stopped (Live r) (fun x => Few n r (4*r) ((r:ℝ)*w^4) x ∧ energy (4*r) x < (r:ℝ)^3)
      ((((r:ℝ)+1)*exp (-L))+exp (-L)) := by
  have wp : 1 ≤ w := by linarith [h.large]
  have rp : (2:ℝ) ≤ r := by exact_mod_cast h.hr
  have p : 0 < w := by linarith
  have r3 : (8:ℝ) ≤ (r:ℝ)^3 := (show (8:ℝ) = 2^3 by norm_num).le.trans
    (pow_le_pow_left₀ (by norm_num) rp _)
  have lw : 1/2 ≤ log w := (le_log_iff_exp_le p).mpr (exp_half.trans (by linarith [h.large]))
  have u : 1+L ≤ (r:ℝ)^3*w := by
    nlinarith only [lu,r3,mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos p)
      (by positivity : 0 ≤ (r:ℝ)^3),mul_le_mul_of_nonneg_right r3 p.le,p]
  have half : (r:ℝ)*w^4 ≤ n/2 := by
    have t := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ wp (by decide : 4 ≤ 10))
      (by positivity : 0 ≤ (r:ℝ))
    nlinarith only [t,h.wide,Nat.cast_nonneg (α := ℝ) n]
  apply (h.few lp u).extend
  apply quad_test (by have := h.hn; omega) half lw (c := w^2) _
    (B := (r:ℝ)^3/2) (by positivity) (by linarith) _ _
  · rw [two_mul,exp_add,exp_log p,sq]
  · nlinarith only [lu,mul_le_mul_of_nonneg_left r3 (by linarith : 0 ≤ log w)]
  nlinarith only [mul_le_mul_of_nonneg_right h.wide (by positivity : 0 ≤ (r:ℝ)^3),
    show 0 ≤ (r:ℝ)^4*w^10 by positivity]

theorem finite_upper (h : Params n r w) (hT : n ≤ T)
    (time : log T + 3*log n ≤ log w * (r:ℝ)^3/4)
    {C δ : ℝ} (size : 8*(r:ℝ)+1 ≤ C*scale n T) (prec : 1/(n:ℝ)^2 ≤ δ) :
    UpperAt C δ n T := by
  have hn := h.hn
  have np : (6:ℝ) ≤ n := by exact_mod_cast hn
  have tp : (6:ℝ) ≤ T := by exact_mod_cast hn.trans hT
  let L := log T + 3*log n
  have lp : 0 ≤ L := add_nonneg (log_nonneg (by linarith))
    (mul_nonneg (by norm_num) (log_nonneg (by linarith)))
  have wp : 1 ≤ w := by linarith [h.large]
  have rn : (r:ℝ)+2 ≤ n := by
    have z := mul_le_mul_of_nonneg_left (one_le_pow₀ wp (n := 10))
      (by positivity : 0 ≤ (r:ℝ))
    nlinarith only [h.wide,z,np]
  have err : (T:ℝ)*(((r:ℝ)+1)*exp (-L)+exp (-L)) ≤ 1/n^2 := by
    unfold L
    rw [exp_neg,exp_add,exp_log (by linarith : (0:ℝ)<T),
      show exp (3*log n) = (n:ℝ)^3 by rw [show (3:ℝ) = ↑(3:ℕ) by norm_num,
        exp_nat_mul,exp_log (by linarith : (0:ℝ)<n)]]
    have : 0 < n := by omega
    have : 0 < T := by omega
    field_simp
    linarith
  apply upper_from_energy (by omega) h.hr (h.final lp time) (by positivity)
    (fun _ _ h => h.2.le)
  · exact err.trans prec
  refine le_trans (add_le_add_right ?_ _) size
  apply (mul_le_mul_of_nonneg_left err (Nat.cast_nonneg n)).trans
  have : 0 < n := by omega
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith

end Carpool
