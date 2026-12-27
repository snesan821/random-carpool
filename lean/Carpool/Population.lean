import Carpool.Initial

noncomputable section
namespace Carpool
open Real Finset
variable {n r : ℕ} {L q : ℝ}

lemma count_anti {j k : ℕ} (h : j ≤ k) (x : State n) : count k x ≤ count j x := by
  refine sum_le_sum fun i _ => ?_
  unfold mark
  split_ifs <;> first | norm_num; done | omega

def Few (n r j : ℕ) (q : ℝ) (x : State n) := Live r x → count j x ≤ q

lemma quad_test (hn : 2 ≤ n) {j : ℕ} (half : q ≤ n/2)
    {B H t c : ℝ} (ht : 1/2 ≤ t) (hc : exp (2*t) ≤ c)
    (bp : 0 ≤ B) (sep : B < H) (cost : L ≤ t*(H-B-2))
    (big : 8*c*q^2*(8*(r:ℝ))^2 ≤ n*B) :
    Stopped (fun x => Live r x ∧ Few n r j q x) (fun x => energy j x < H)
      (exp (-L)) := by
  apply exponential hn (energy j) B 2 H t L (by linarith) _ sep cost
  · intro A p x _ i k ik
    linarith [(step_energy A p x j ik).1]
  · intro A p x h top _
    exact energy_drift hn A p x j (8*r) h.1.1 ht hc (h.2 h.1) half (by
      push_cast
      exact big.trans_lt (mul_lt_mul_of_pos_left top (by exact_mod_cast (by omega : 0 < n))))
  simpa [energy,sqOver,over] using bp

def level (n r k : ℕ) := (n:ℝ) / (4096*(r:ℝ)^2*exp (2^k/2))

lemma level_half (hr : 2 ≤ r) (k : ℕ) : level n r k ≤ n/2 := by
  have rr : (2:ℝ) ≤ r := by exact_mod_cast hr
  have a : 2 ≤ 4096*(r:ℝ)^2 := by nlinarith
  have b := one_le_exp_iff.mpr (by positivity : 0 ≤ (2:ℝ)^k/2)
  exact div_le_div_of_nonneg_left (by positivity) (by norm_num)
    (a.trans (le_mul_of_one_le_right (by positivity) b))

lemma level_sq (hr : 2 ≤ r) (k : ℕ) :
    8*4*(level n r k)^2*(8*(r:ℝ))^2 = n*(level n r (k+1)/2) := by
  have rp : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  unfold level
  rw [show (2:ℝ)^(k+1)/2 = 2^k/2+2^k/2 by ring,exp_add]
  field_simp
  ring

lemma exp_half : exp (1/2) ≤ 2 := by
  have h := Orientation.posExp (x := 1/2) (by norm_num) (by norm_num)
  unfold Orientation.excess at h
  linarith

lemma exp_one : exp 1 ≤ 4 := by
  rw [show (1:ℝ) = 1/2+1/2 by norm_num,exp_add]
  nlinarith [exp_half,exp_pos (1/2)]

lemma thin (hn : 2 ≤ n) (hr : 2 ≤ r) (lp : 0 ≤ L) (floor : 4+4*L ≤ q)
    (init : Stopped (Live r) (Few n r (r+1) (level n r 0)) (exp (-L))) (k : ℕ) :
    Stopped (Live r) (Few n r (r+1+k) (max q (level n r k))) (((k:ℝ)+1)*exp (-L)) := by
  induction k with
  | zero =>
    apply Stopped.relax hn init (Q := fun x => count (r+1) x ≤ max q (level n r 0))
    · exact fun _ e p => (p e).trans (le_max_right _ _)
    · simp
    positivity
  | succ k ih =>
    rw [Nat.cast_succ]
    by_cases c : level n r k ≤ q
    · rw [max_eq_left c] at ih
      apply Stopped.relax hn ih (Q := fun x => count (r+1+(k+1)) x ≤ max q (level n r (k+1)))
      · exact fun x e p => (count_anti (by omega) x).trans ((p e).trans (le_max_left _ _))
      · gcongr; linarith
      positivity
    rw [max_eq_right (le_of_not_ge c)] at ih
    let H := max q (level n r (k+1))
    have large := floor.trans (le_max_left q (level n r (k+1)))
    change 4+4*L ≤ H at large
    have sq := quad_test (n := n) (r := r) (j := r+1+k) (L := L) hn (level_half hr k)
      (le_refl (1/2:ℝ)) (c := 4) (by convert exp_one using 2; norm_num)
      (B := H/2) (H := H) (by linarith) (by linarith) (by linarith)
      (by rw [level_sq hr]; gcongr; exact le_max_right _ _)
    apply Stopped.relax hn (ih.extend sq) (Q := fun x => count (r+1+(k+1)) x ≤ H)
    · intro x _ h
      rw [← Nat.add_assoc]
      exact (energy_count _ x).trans h.2.le
    · exact le_of_eq (by ring)
    positivity

def startCap (n r : ℕ) (L : ℝ) := 256*(threshold n r + 1 + L)

/-- Small horizons thin repeatedly. For large horizons the initial pair
estimate already suffices after dividing by the square of the level gap. -/
lemma population (hn : 6 ≤ n) (hr : 2 ≤ r) (ht : seed r ≤ 1/8) (lp : 0 ≤ L)
    (cases : startCap n r L ≤ (r:ℝ)^2*q ∨
      (startCap n r L ≤ level n r 0 ∧ 4+4*L ≤ q ∧ level n r r ≤ q)) :
    Stopped (Live r) (Few n r (4*r) q) (((r:ℝ)+1)*exp (-L)) := by
  have hn' : 2 ≤ n := by omega
  have init := initial hn ht lp
  have cap (x : State n) (h : Live r x) (p : Orientation.potential (seed r) x <
      threshold n r + 1 + L) : energy r x ≤ startCap n r L :=
    (absolute_energy hn' hr h.2).trans (mul_le_mul_of_nonneg_left p.le (by norm_num))
  rcases cases with big|⟨small,floor,last⟩
  · apply Stopped.relax hn' init (Q := fun x => count (4*r) x ≤ q)
    · intro x e p
      have rp : 0 < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
      apply le_of_mul_le_mul_left _ (pow_pos rp 2)
      refine le_trans ?_ ((cap x e p).trans big)
      unfold count energy
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      unfold mark sqOver over
      split
      · rw [mul_one]
        exact pow_le_pow_left₀ rp.le (by exact_mod_cast (by omega : r ≤ (x i).natAbs-r)) _
      rw [mul_zero]; positivity
    · exact le_mul_of_one_le_left (exp_pos _).le (by simp)
    positivity
  have low : Stopped (Live r) (Few n r (r+1) (level n r 0)) (exp (-L)) :=
    Stopped.relax hn' init (Q := fun x => count (r+1) x ≤ level n r 0)
      (fun x e p => (energy_count r x).trans ((cap x e p).trans small)) le_rfl (exp_pos _).le
  have hi := thin hn' hr lp floor low r
  rw [max_eq_left last] at hi
  exact Stopped.relax hn' hi (Q := fun x => count (4*r) x ≤ q)
    (fun x e p => (count_anti (by omega) x).trans (p e)) le_rfl (by positivity)

end Carpool
