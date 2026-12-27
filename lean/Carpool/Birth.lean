import Carpool.Cube

noncomputable section
namespace Carpool
open Real Finset
variable {n j : ℕ}

def atVal (z x : ℤ) : ℝ := if x = z then 1 else 0
def number (z : ℤ) (x : State n) := ∑ i, atVal z (x i)

lemma cohort (x : State n) (j : ℕ) :
    ∃ z : ℤ, z.natAbs = j ∧ count j x ≤ 2*number z x + count (j+1) x := by
  have l : count j x ≤ number j x + number (-(j:ℤ)) x + count (j+1) x := by
    unfold count number
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    unfold atVal mark
    split_ifs <;> first | norm_num; done | omega
  rcases le_total (number j x) (number (-(j:ℤ)) x) with h|h
  · exact ⟨-(j:ℤ),by simp,by linarith⟩
  exact ⟨j,by simp,by linarith⟩

lemma count_change (A : Rule n) (p : Past n) (x : State n) (j : ℕ)
    {i k : V n} (ik : i ≠ k) :
    let d := count (j+1) (step A p x i k) - count (j+1) x;
    -(mark (j+1) (x i) + mark (j+1) (x k)) ≤ d ∧
    (x i = x k → (x i).natAbs = j → 1 ≤ d) := by
  have pair {v w : V n} (vw : v ≠ w) :
      let d := count (j+1) (give x v w) - count (j+1) x;
      -(mark (j+1) (x v) + mark (j+1) (x w)) ≤ d ∧
      (x v = x w → (x v).natAbs = j → 1 ≤ d) := by
    dsimp only [count]
    rw [give_swap x vw]
    constructor
    · unfold mark; split_ifs <;> norm_num
    intro e h
    unfold mark
    split_ifs <;> first | norm_num; done | omega
  dsimp only [step]
  split
  · exact pair ik
  have a := pair ik.symm
  rw [add_comm]
  exact ⟨a.1,fun e h => a.2 e.symm (e ▸ h)⟩

lemma bounded_loss (A : Rule n) (p : Past n) (x : State n) (j : ℕ)
    {i k : V n} (ik : i ≠ k) :
    count (j+1) x - count (j+1) (step A p x i k) ≤ 2 := by
  have a := (count_change A p x j ik).1
  unfold mark at a
  split_ifs at a <;> linarith

lemma birth (A : Rule n) (p : Past n) (x : State n) {z : ℤ} (hz : z.natAbs = j)
    {i k : V n} (ik : i ≠ k) :
    exp (count (j+1) x - count (j+1) (step A p x i k))-1 ≤
      16*(mark (j+1) (x i) + mark (j+1) (x k)) - atVal z (x i)*atVal z (x k)/2 := by
  obtain ⟨a,b⟩ := count_change A p x j ik
  have big : exp (count (j+1) x - count (j+1) (step A p x i k)) ≤ 16 := by
    apply (exp_le_exp.mpr (bounded_loss A p x j ik)).trans
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    nlinarith [exp_one,exp_pos 1]
  by_cases t : x i = z ∧ x k = z
  · have h := b (t.1.trans t.2.symm) (t.1.symm ▸ hz)
    have ne := Orientation.negExp (r := 1) (x := count (j+1) x -
      count (j+1) (step A p x i k)) zero_le_one le_rfl (by linarith)
    unfold Orientation.excess at ne
    unfold atVal mark
    split_ifs <;> linarith
  have zero : atVal z (x i) * atVal z (x k) = 0 := by
    unfold atVal; split_ifs <;> first | norm_num; done | tauto
  rw [zero,zero_div,sub_zero]
  by_cases h : 1 ≤ mark (j+1) (x i) + mark (j+1) (x k)
  · linarith
  have eq : mark (j+1) (x i) + mark (j+1) (x k) = 0 := by
    unfold mark at h ⊢; split_ifs at * <;> linarith
  rw [eq,mul_zero,sub_nonpos,exp_le_one_iff]
  linarith

lemma birth_tally (u v : V n → ℝ) :
    (∑ i, ∑ k, (16*(u i+u k)-v i*v k/2 + if i=k then (1:ℝ) else 0)) =
    32*n*(∑ i,u i) - (∑ i,v i)^2/2 + n := by
  simp only [sum_add_distrib,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,
    sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,div_eq_mul_inv,← sum_mul,← mul_sum]
  ring

/-- A large population at height j pays for exponential growth of a
lower barrier for the count at j+1, for either choice of orientation. -/
lemma births (hn : 2 ≤ n) (A : Rule n) (p : Past n) (x : State n)
    {m b : ℝ} (hp : 0 ≤ m) (hm : m ≤ n) (bp : 0 ≤ b)
    (small : 10^6*n*(b+1) ≤ m^2)
    (many : m/2 ≤ count j x) (few : count (j+1) x ≤ b) :
    avg (fun i k => exp (count (j+1) x - count (j+1) (step A p x i k))) ≤ exp (-(b/n)) := by
  have np : (2:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨z,hz,e⟩ := cohort x j
  have mb : 4*b ≤ m := by
    apply le_of_mul_le_mul_left _ (by linarith : (0:ℝ)<n)
    nlinarith
  have size : m/8 ≤ number z x := by linarith
  let G := fun i k => 16*(mark (j+1) (x i)+mark (j+1) (x k)) -
      atVal z (x i)*atVal z (x k)/2 + if i=k then (1:ℝ) else 0
  apply le_trans _ (add_one_le_exp _)
  rw [← sub_le_iff_le_add,← avg_sub_one hn]
  refine le_trans (b := avg G) (avg_mono ?_) (full_avg hn ?_ ?_)
  · intro i k ik
    simpa only [G,ite_eq_right ik,add_zero] using birth A p x hz ik
  · intro i
    unfold G mark atVal
    rw [ite_eq_left (rfl : i = i)]
    split_ifs <;> norm_num
  · unfold G
    rw [birth_tally]
    change 32*n*count (j+1) x - (number z x)^2/2 + n ≤ _
    rw [show -(b/(n:ℝ))*((n:ℝ)*(n-1)) = -b*(n-1) by
      have : (0:ℝ) < n := by linarith
      field_simp]
    nlinarith only [small,pow_le_pow_left₀ (by positivity : 0 ≤ m/8) size 2,
      mul_le_mul_of_nonneg_left few (Nat.cast_nonneg n),bp,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) bp,Nat.cast_nonneg (α := ℝ) n]

end Carpool
