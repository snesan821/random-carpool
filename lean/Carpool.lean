import Carpool.Bridge

/-! The three claims of `Statement` and their proofs. -/

namespace RandomCarpool
open Real

theorem largeN : LargeN := by
  intro ε p l
  obtain ⟨N,_,h⟩ := Carpool.large p l
  exact ⟨N,fun n T hn ht top =>
    ⟨Carpool.upper (h n T hn ht top).1,Carpool.lower (h n T hn ht top).2⟩⟩

theorem allN : AllN := by
  intro ε p l
  obtain ⟨N,hN,h⟩ := Carpool.large p l
  obtain ⟨c,C,hc,hC,r⟩ := Carpool.all (B := (N : ℝ) ^ (3 - ε)) hN (by positivity) (by positivity)
    (fun n hn => rpow_le_rpow (by positivity) (by exact_mod_cast hn.le) (by linarith)) h
  exact ⟨c,C,hc,hC,fun n T hn ht top =>
    ⟨Carpool.upper (r n T hn ht top).1,Carpool.lower (r n T hn ht top).2⟩⟩

theorem question4 : Question4 := by
  intro a ha
  obtain ⟨M,hM,h⟩ := Carpool.large one_pos le_rfl
  let N := max M ⌈a⌉₊
  have big (n T : ℕ) (hn : N ≤ n) (ht : n ≤ T) (top : (T : ℝ) ≤ exp (a * n)) :
      Carpool.UpperAt 12809 (1 / (n : ℝ) ^ 2) n T ∧ Carpool.LowerAt (1 / 128) (1 / n) n T := by
    have an : a ≤ n := (Nat.le_ceil a).trans (by exact_mod_cast (le_max_right M _).trans hn)
    have r := h n T ((le_max_left _ _).trans hn) ht (top.trans (exp_le_exp.mpr (by
      rw [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, rpow_natCast, sq]
      exact mul_le_mul_of_nonneg_right an (by positivity))))
    norm_num at r ⊢
    exact r
  constructor
  · obtain ⟨c,C,hc,hC,r⟩ := Carpool.all (B := a * N) (hM.trans (le_max_left _ _))
      (by norm_num : (0 : ℝ) ≤ 12809) (by positivity)
      (fun n hn => mul_le_mul_of_nonneg_left (by exact_mod_cast hn.le) ha.le) big
    exact ⟨c,C,hc,hC,fun n T hn ht top =>
      Carpool.squeeze (Carpool.upper (r n T hn ht top).1) (Carpool.lower (r n T hn ht top).2)⟩
  · refine ⟨N,fun n T hn ht top => ?_⟩
    obtain ⟨u,l⟩ := big n T hn ht top
    obtain ⟨x,y⟩ := Carpool.squeeze (Carpool.upper u) (Carpool.lower l)
    exact ⟨x,y,Carpool.upper u⟩

end RandomCarpool

#print axioms RandomCarpool.largeN
#print axioms RandomCarpool.allN
#print axioms RandomCarpool.question4
