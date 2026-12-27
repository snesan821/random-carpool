import Carpool.Short
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace Carpool
open Real Filter

lemma lower_uniform {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/100) :
    ∀ᶠ n : ℕ in atTop, ∀ T : ℕ, n ≤ T → Within a n T →
      LowerAt (1/128) (1/n) n T := by
  filter_upwards [valid_schedule,log_grows.eventually_ge_atTop 32,
    (tendsto_log_atTop.comp log_grows).eventually_ge_atTop 32]
    with n h hx hy
  intro T ht top
  change 32 ≤ log (log n) at hy
  have hn := h.hn
  have np : (2:ℝ) ≤ n := by exact_mod_cast hn
  let b := (1:ℝ)/128 * scale n T
  have bp : 0 ≤ b := by
    have s := (scale_bounds ha ha' (by linarith) ht top).2.1
    unfold b; linarith
  have hsmall : 1/(n:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) np
  have bound (A : Rule n) : value T (below (2*b)) A ≤ 1/(n:ℝ) := by
    have l : log (log n) /16 < (layers n:ℝ) + 1 := Nat.lt_floor_add_one _
    have c : root n T /4 < (blocks n T:ℝ) + 1 := Nat.lt_floor_add_one _
    by_cases e : 2*b ≤ (layers n:ℝ)
    · exact (earlier hn A ht e).trans (schedule_tail h A)
    have q : 2*b ≤ (blocks n T:ℝ) := by
      change ¬ 2*((1:ℝ)/128*(log (log n)+root n T)) ≤ (layers n:ℝ) at e
      change 2*((1:ℝ)/128*(log (log n)+root n T)) ≤ _
      linarith
    exact (earlier hn A le_rfl q).trans (cube_tail ha ha' hn hx ht top A)
  exact lower_from_tail hn bp hsmall bound

/-- Both bounds up to `exp(n^(3-ε))` with explicit constants. -/
theorem large {ε : ℝ} (p : 0 < ε) (l : ε ≤ 1) :
    ∃ N : ℕ, 6 ≤ N ∧ ∀ n T : ℕ, N ≤ n → n ≤ T → (T:ℝ) ≤ exp ((n:ℝ)^(3-ε)) →
      UpperAt (12800/ε+9) (1/(n:ℝ)^2) n T ∧ LowerAt (1/128) (1/n) n T := by
  have ha : 0 < ε/100 := by positivity
  have ha' : ε/100 ≤ 1/100 := by linarith
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((eventually_ge_atTop (6:ℕ)).and
    ((upper_uniform ha ha').and (lower_uniform ha ha')))
  refine ⟨N,(hN N le_rfl).1,?_⟩
  intro n T hn ht top
  obtain ⟨six,u,v⟩ := hN n hn
  have np : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have tp : 0 < (T:ℝ) := by exact_mod_cast (by omega : 0 < T)
  have w : Within (ε/100) n T := by
    apply ((log_le_iff_le_exp tp).mpr top).trans_eq
    rw [rpow_def_of_pos np]
    congr 1
    ring
  have e : 8*(factor (ε/100)+1)+1 = 12800/ε+9 := by
    unfold factor
    field_simp
    ring
  exact ⟨e ▸ u T ht w,v T ht w⟩

/-! The finitely many smaller groups. -/

variable {n T : ℕ}

lemma scale_ge (hn : 3 ≤ n) (ht : n ≤ T) : 1 ≤ scale n T := by
  have np : (3:ℝ) ≤ n := by exact_mod_cast hn
  have x : 1 ≤ log n := by
    rw [le_log_iff_exp_le (by linarith)]
    linarith [exp_one_lt_d9]
  have r := (root_cube x ht).1
  change 1 ≤ log (log n) + root n T
  linarith [log_nonneg x]

lemma scale_le (hn : 3 ≤ n) (ht : n ≤ T) {B : ℝ} (hB : log T ≤ B) :
    scale n T ≤ n + B := by
  have np : (3:ℝ) ≤ n := by exact_mod_cast hn
  have x : 1 ≤ log n := by
    rw [le_log_iff_exp_le (by linarith)]
    linarith [exp_one_lt_d9]
  obtain ⟨r,c⟩ := root_cube x ht
  have a : root n T ≤ root n T ^ 3 := le_self_pow₀ r (by decide)
  have b : root n T ^ 3 ≤ root n T ^ 3 * log n := le_mul_of_one_le_right (by positivity) x
  have l := log_le_sub_one_of_pos (by linarith : 0 < log n)
  have m := log_le_sub_one_of_pos (by linarith : (0:ℝ) < n)
  change log (log n) + root n T ≤ _
  linarith

/-- Greedy never lets anybody reach height `n`. -/
lemma cap (hn : 2 ≤ n) (tie : Rule n) (T : ℕ) {pay : ℕ → ℝ} {b : ℝ}
    (h : ∀ d, d < n → pay d ≤ b) : value T pay (greedy tie) ≤ b :=
  deterministic hn tie h T [] 0 0 (walls_zero le_rfl) (by simp) (by omega)

lemma value_mono (A : Rule n) (T : ℕ) {f g : ℕ → ℝ} (h : ∀ d, f d ≤ g d) :
    value T f A ≤ value T g A := by
  rw [as_walk,as_walk]
  exact walk_mono fun _ _ _ _ => h _

lemma value_const (hn : 2 ≤ n) (A : Rule n) (T : ℕ) (c : ℝ) : value T (fun _ => c) A = c := by
  rw [as_walk,walk_const hn]

lemma lifted (i j : V n) (h : i ≠ j) (x : State n) (z : x = 0) : 1 ≤ height (give x i j) := by
  refine le_trans ?_ (le_height _ i)
  subst z
  simp [give,h]

/-- After the first ride somebody has balance one. -/
lemma first (hn : 2 ≤ n) (A : Rule n) (hT : 1 ≤ T) {pay : ℕ → ℝ} {b : ℝ}
    (h : ∀ d, 1 ≤ d → pay d ≤ b) : value T pay A ≤ b := by
  have go (t : ℕ) (p : Past n) (x : State n) (D : ℕ) (hD : 1 ≤ D) : run A pay t p x D ≤ b := by
    induction t generalizing p x D with
    | zero => exact h _ hD
    | succ t ih => exact avg_cap hn fun _ _ _ => ih _ _ _ (hD.trans (le_max_left _ _))
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' hT
  refine avg_cap hn fun i j ij => go _ _ _ _ (le_max_of_le_right ?_)
  unfold step
  split
  · exact lifted i j ij _ rfl
  · exact lifted j i ij.symm _ rfl

lemma first_ge (hn : 2 ≤ n) (A : Rule n) (hT : 1 ≤ T) :
    1 ≤ value T (fun D => (D:ℝ)) A := by
  have e : 2 ≤ value T (fun D => (D:ℝ)) A + value T (fun D => if D = 0 then 2 else 1) A := by
    rw [as_walk,as_walk,← walk_add]
    apply (walk_const hn A T 2).symm.le.trans
    apply walk_mono
    intro _ _ D _
    by_cases z : D = 0
    · simp [z]
    · have : (1:ℝ) ≤ D := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr z
      simp only [ite_eq_right z]
      linarith
  have f := first hn A hT (pay := fun D => if D = 0 then (2:ℝ) else 1) (b := 1)
    (fun d hd => by rw [ite_eq_right (by omega)])
  linarith

/-- Bounds from `N` on give bounds for every `n ≥ 3`, with other constants. The horizon is
`exp (H n)`. -/
theorem all {N : ℕ} {C₀ B : ℝ} {H : ℕ → ℝ} (hN : 6 ≤ N) (hC : 0 ≤ C₀) (hB : 0 ≤ B)
    (small : ∀ n : ℕ, n < N → H n ≤ B)
    (h : ∀ n T : ℕ, N ≤ n → n ≤ T → (T:ℝ) ≤ exp (H n) →
      UpperAt C₀ (1/(n:ℝ)^2) n T ∧ LowerAt (1/128) (1/n) n T) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n T : ℕ, 3 ≤ n → n ≤ T → (T:ℝ) ≤ exp (H n) →
      UpperAt C (1/(n:ℝ)^2) n T ∧ LowerAt c (1/n) n T := by
  have Np : (6:ℝ) ≤ N := by exact_mod_cast hN
  let S : ℝ := N + B
  have Sp : 6 ≤ S := le_add_of_le_of_nonneg Np hB
  let C : ℝ := C₀+N
  have C1 : C₀ ≤ C := le_add_of_nonneg_right (by linarith)
  have C2 : (N:ℝ) ≤ C := le_add_of_nonneg_left hC
  let c : ℝ := min (1/128) (1/S)
  refine ⟨c,C,lt_min (by norm_num) (by positivity),by linarith,?_⟩
  intro n T hn ht top
  have np : (3:ℝ) ≤ n := by exact_mod_cast hn
  have s1 := scale_ge hn ht
  by_cases big : N ≤ n
  · obtain ⟨u,v⟩ := h n T big ht top
    have cu := mul_le_mul_of_nonneg_right C1 (by linarith : 0 ≤ scale n T)
    have cv := mul_le_mul_of_nonneg_right (min_le_left (1/128) (1/S)) (by linarith : 0 ≤ scale n T)
    refine ⟨fun A => ⟨(u A).1.trans cu,le_trans (value_mono _ _ ?_) (u A).2⟩,
      fun A => ⟨cv.trans (v A).1,le_trans (value_mono _ _ ?_) (v A).2⟩⟩
    · intro d
      split_ifs <;> first | norm_num; done | exact absurd (cu.trans_lt (by assumption)) (by assumption)
    · intro d
      split_ifs <;> first | norm_num; done | exact absurd ((by assumption : (d:ℝ) < _).trans_le cv) (by assumption)
  have less : (n:ℝ) ≤ N := by exact_mod_cast (Nat.le_of_not_le big)
  have tp : 0 < (T:ℝ) := by exact_mod_cast (by omega : 0 < T)
  have sS : scale n T ≤ S := by
    refine (scale_le hn ht ((log_le_iff_le_exp tp).mpr top)).trans (add_le_add less ?_)
    exact small n (Nat.lt_of_not_le big)
  have cs : c*scale n T ≤ 1 := by
    refine (mul_le_mul (min_le_right _ _) sS (by linarith) (by positivity)).trans_eq ?_
    exact one_div_mul_cancel (by linarith)
  have nC : (n:ℝ) ≤ C*scale n T :=
    (less.trans C2).trans (le_mul_of_one_le_right (by linarith) s1)
  refine ⟨fun tie => ⟨cap (by omega) tie T ?_,cap (by omega) tie T ?_⟩,
    fun A => ⟨cs.trans (first_ge (by omega) A (by omega)),first (by omega) A (by omega) ?_⟩⟩
  · exact fun d hd => le_trans (by exact_mod_cast hd.le) nC
  · intro d hd
    rw [ite_eq_right]
    · positivity
    exact not_lt.mpr (le_trans (by exact_mod_cast hd.le) nC)
  · intro d hd
    rw [ite_eq_right]
    · positivity
    exact not_lt.mpr (cs.trans (by exact_mod_cast hd))

end Carpool
