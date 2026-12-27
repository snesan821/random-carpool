import Carpool.Birth

noncomputable section
namespace Carpool
open Real Finset
variable {n k j : ℕ} {m : ℕ → ℝ}

/-- Stagger linear lower targets by one time interval per level.
All levels run concurrently. Their expected deficits are controlled by induction. -/
def target (n k : ℕ) (m : ℕ → ℝ) (j t : ℕ) :=
  m j * ((k:ℝ)*t/n + 1 - j)
def deficit (n k : ℕ) (m : ℕ → ℝ) (j t : ℕ) : Pay n :=
  fun _ x _ => exp (target n k m j t - count j x)

structure Schedule (n k : ℕ) (m : ℕ → ℝ) : Prop where
  hn : 2 ≤ n
  room : 4*k ≤ n
  nonneg : ∀ j, 0 ≤ m j
  cap : ∀ j, m j ≤ n
  initial : m 0 * (k+1) ≤ n
  step : ∀ j, j < k → 10^6*n*((k:ℝ)*m (j+1)+1) ≤ m j ^ 2
  finish : (k:ℝ)*log (18*n) + log n ≤ m k

lemma ramp_step (h : Schedule n k m) (hj : j < k) (A : Rule n) {t : ℕ} (ht : t+1 ≤ n)
    (p : Past n) (x : State n) (D : ℕ) :
    advance A (deficit n k m (j+1) (t+1)) p x D ≤
    deficit n k m (j+1) t p x D + (16 + deficit n k m j t p x D) := by
  let b := (k:ℝ)*m (j+1)
  let y := target n k m (j+1) (t+1)
  have np : (2:ℝ) ≤ n := by exact_mod_cast h.hn
  have pos : (0:ℝ) < n := by linarith
  have mp := h.nonneg (j+1)
  have bp : 0 ≤ b := by unfold b; positivity
  have sm : 10^6*n*(b+1) ≤ m j ^ 2 := h.step j hj
  have mb : 4*b ≤ m j := by
    apply le_of_mul_le_mul_left _ pos
    nlinarith [h.cap j,h.nonneg j]
  have cap : y ≤ b := by
    unfold y target b
    rw [mul_comm (k:ℝ) (m (j+1))]
    apply mul_le_mul_of_nonneg_left _ mp
    have a : (↑(t+1:ℕ):ℝ) ≤ n := by exact_mod_cast ht
    have z := (div_le_iff₀ pos).mpr
      (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg k))
    rw [Nat.cast_succ j]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have weak : 0 ≤ deficit n k m (j+1) t p x D := (exp_pos _).le
  have prev : 0 ≤ deficit n k m j t p x D := (exp_pos _).le
  by_cases low : y ≤ count (j+1) x
  · apply avg_cap h.hn
    intro i l il
    refine le_trans (b := 16) ?_ (by linarith)
    change exp (y - count (j+1) (step A p x i l)) ≤ _
    apply (exp_le_exp.mpr (show y - count (j+1) (step A p x i l) ≤ 2 by
      linarith [bounded_loss A p x j il])).trans
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    nlinarith [exp_one,exp_pos 1]
  have gt := lt_of_not_ge low
  by_cases many : m j /2 ≤ count j x
  · have drift := births h.hn A p x (h.nonneg j) (h.cap j) bp sm many (gt.le.trans cap)
    have shift : y - b/n = target n k m (j+1) t := by
      unfold y target b
      push_cast
      ring
    refine le_trans ?_ (le_add_of_nonneg_right (by linarith : 0 ≤ 16+deficit n k m j t p x D))
    have z := mul_le_mul_of_nonneg_left drift (exp_pos (y-count (j+1) x)).le
    rw [← avg_mul,← exp_add] at z
    apply le_trans _ (z.trans_eq (show _ = deficit n k m (j+1) t p x D by
      dsimp only [deficit]; rw [← shift]; congr 1; ring))
    apply avg_mono
    intro i l _
    change exp (y - count (j+1) (step A p x i l)) ≤ _
    rw [← exp_add]
    exact le_of_eq (by congr 1; ring)
  have positive := (count_nn (j+1) x).trans_lt gt
  have lag : 0 < (k:ℝ)*t/n + k/n - j := by
    unfold y target at positive
    push_cast at positive
    by_contra! no
    rw [mul_add,mul_one,add_div] at positive
    nlinarith
  have a : (k:ℝ)/n ≤ 1/4 := by
    rw [div_le_iff₀ pos]
    have : 4*(k:ℝ) ≤ n := by exact_mod_cast h.room
    linarith
  have bound : 3/4*m j ≤ target n k m j t := by
    unfold target
    nlinarith [h.nonneg j]
  apply avg_cap h.hn
  intro i l _
  refine le_trans (b := deficit n k m j t p x D) ?_ (by linarith)
  apply exp_le_exp.mpr
  change y - count (j+1) (step A p x i l) ≤ target n k m j t - count j x
  linarith [count_nn (j+1) (step A p x i l)]

lemma ramp_mean (h : Schedule n k m) (A : Rule n) (hj : j ≤ k) {t : ℕ} (ht : t ≤ n) :
    walk A t (deficit n k m j t) ≤ (18*(n:ℝ))^j := by
  have np : (2:ℝ) ≤ n := by exact_mod_cast h.hn
  have pos : (0:ℝ) < n := by linarith
  induction j generalizing t with
  | zero =>
    rw [pow_zero]
    apply le_trans _ (walk_const h.hn A t 1).le
    apply walk_mono
    intro p x D _
    apply exp_le_one_iff.mpr
    have cap : (k:ℝ)*t/n ≤ k := (div_le_iff₀ pos).mpr
      (mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (Nat.cast_nonneg k))
    simp only [target,Nat.cast_zero,sub_zero,count,mark,Nat.zero_le,ite_true,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,sub_nonpos]
    exact le_trans (mul_le_mul_of_nonneg_left (add_le_add_left cap _) (h.nonneg 0)) h.initial
  | succ j ih =>
    let M := (18*(n:ℝ))^j
    have mp : 1 ≤ M := one_le_pow₀ (by linarith : (1:ℝ) ≤ 18*n)
    have steps : walk A t (deficit n k m (j+1) t) ≤ 1+t*(16+M) := by
      induction t with
      | zero =>
        simp only [walk,Function.iterate_zero_apply,Nat.cast_zero,zero_mul,add_zero,deficit,
          exp_le_one_iff,sub_nonpos]
        refine le_trans ?_ (count_nn _ _)
        unfold target
        simp only [Nat.cast_zero,Nat.cast_succ,mul_zero,zero_div]
        nlinarith [h.nonneg (j+1),Nat.cast_nonneg (α := ℝ) j]
      | succ t it =>
        rw [last]
        apply le_trans (walk_mono (fun p x D _ => ramp_step h hj A ht p x D))
        rw [walk_add,walk_add,walk_const h.hn,Nat.cast_succ]
        have a := it (by omega)
        have b : walk A t (deficit n k m j t) ≤ M := ih (by omega) (by omega)
        linarith
    rw [pow_succ]
    change _ ≤ M * _
    have t' : (t:ℝ) ≤ n := by exact_mod_cast ht
    nlinarith

lemma schedule_tail (h : Schedule n k m) (A : Rule n) :
    value n (below k) A ≤ 1/(n:ℝ) := by
  have np : (2:ℝ) ≤ n := by exact_mod_cast h.hn
  have pos : (0:ℝ) < n := by linarith
  have a : exp (m k)*value n (below k) A ≤ (18*(n:ℝ))^k := by
    rw [as_walk,← walk_mul]
    apply le_trans _ (ramp_mean h A le_rfl le_rfl)
    apply walk_mono
    intro p x D hd
    simp only [below,Nat.cast_lt,deficit]
    split
    · have z : count k x = 0 := sum_eq_zero fun i _ =>
        ite_eq_right (by have := le_height x i; omega)
      have e : target n k m k n = m k := by
        unfold target
        rw [mul_div_cancel_right₀ _ pos.ne']
        ring
      simp [z,e]
    rw [mul_zero]; positivity
  have l : (18*(n:ℝ))^k * n ≤ exp (m k) := by
    have f := exp_le_exp.mpr h.finish
    rwa [exp_add,exp_nat_mul,exp_log (by positivity : (0:ℝ) < 18*n), exp_log pos] at f
  rw [le_div_iff₀ pos]
  apply le_of_mul_le_mul_left _ (exp_pos (m k))
  rw [← mul_assoc,mul_one]
  exact (mul_le_mul_of_nonneg_right a pos.le).trans l

end Carpool
