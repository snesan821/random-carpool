import Carpool.Walk
import Mathlib.Data.Int.Interval

noncomputable section
namespace Carpool
open Real Finset
variable {n r : ℕ}

def pool (s : Finset (V n)) (x : State n) := ∑ i ∈ s, (x i : ℝ)^2

lemma equal_pair (x : State n) (h : height x < r)
    {s : Finset (V n)} (hs : s.card = 2*r) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ x i = x j := by
  by_contra! bad
  have inj : Set.InjOn x s := fun i hi j hj e => by
    by_contra ne
    exact bad i hi j hj ne e
  have sub : s.image x ⊆ Icc (1-(r:ℤ)) ((r:ℤ)-1) := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    have := le_height x i
    rw [mem_Icc]
    omega
  have le := card_le_card sub
  rw [card_image_of_injOn inj,hs,Int.card_Icc] at le
  omega

lemma pool_grow (x : State n) {s : Finset (V n)} {i j : V n}
    (hi : i ∈ s) (hj : j ∈ s) (ij : i ≠ j) (e : x i = x j) :
    pool s (give x i j) = pool s x + 2 := by
  unfold pool
  rw [← sub_eq_iff_eq_add',← sum_sub_distrib]
  rw [← sum_erase_add s _ hi,
      ← sum_erase_add (s.erase i) _ (mem_erase.mpr ⟨ij.symm,hj⟩)]
  rw [sum_eq_zero (fun v hv => by
    simp only [mem_erase] at hv
    simp [give,hv.1,hv.2.1])]
  simp [give,ij,ij.symm,e]
  ring

lemma pool_cap {s : Finset (V n)} (hs : s.card = 2*r) {x : State n}
    (h : height x < r) : pool s x + 2 ≤ 4*(r:ℝ)^3 := by
  have cap : pool s x ≤ ∑ _i ∈ s, (r:ℝ)^2 := by
    refine sum_le_sum fun i _ => ?_
    have e := le_height x i
    have u : (x i:ℝ) ≤ r := by exact_mod_cast (by omega : x i ≤ (r:ℤ))
    have l : -(r:ℝ) ≤ x i := by exact_mod_cast (by omega : -(r:ℤ) ≤ x i)
    nlinarith
  rw [sum_const,nsmul_eq_mul,hs] at cap
  push_cast at cap
  have rr : (1:ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  nlinarith only [cap,one_le_pow₀ rr (n := 3)]

def chance (n r : ℕ) := exp (-8*(r:ℝ)^3 * log n)
def bonus (s : Finset (V n)) (r : ℕ) (x : State n) :=
  exp (2*(pool s x - 4*(r:ℝ)^3)*log n)
def remain (s : Finset (V n)) (r : ℕ) : Pay n :=
  fun _ x D => if D < r then 2-bonus s r x else 0

lemma bonus_cap (hn : 2 ≤ n) {s : Finset (V n)} (hs : s.card = 2*r) {x : State n}
    (h : height x < r) : chance n r ≤ bonus s r x ∧ (n:ℝ)^4*bonus s r x ≤ 1 ∧
    bonus s r x ≤ 1 := by
  have np : (2:ℝ) ≤ n := by exact_mod_cast hn
  have l := log_nonneg (by linarith : (1:ℝ) ≤ n)
  have a : 0 ≤ pool s x := sum_nonneg fun _ _ => sq_nonneg _
  have b := pool_cap hs h
  unfold chance bonus
  refine ⟨exp_le_exp.mpr (by nlinarith),?_,exp_le_one_iff.mpr (by nlinarith)⟩
  rw [show (n:ℝ)^4 = exp (4*log n) by
    rw [show (4:ℝ) = ↑(4:ℕ) by norm_num,exp_nat_mul,exp_log (by linarith : 0 < (n:ℝ))],
    ← exp_add,exp_le_one_iff]
  nlinarith

lemma one_draw (hn : 2 ≤ n) {i j : V n} (ij : i ≠ j) {f : V n → V n → ℝ}
    {b : ℝ} (cap : ∀ u v, f u v ≤ 2) (hit : f i j ≤ 2-b) :
    avg f ≤ 2 - b/((n:ℝ)*(n-1)) := by
  let g := fun u v => if i = u ∧ j = v then -b else 0
  have z : avg g = -b/((n:ℝ)*(n-1)) := by
    have a (u v) : (if u = v then 0 else g u v) =
        if i = u then (if j = v then -b else 0) else 0 := by
      unfold g
      split_ifs <;> grind
    unfold avg
    simp only [a]
    rw [sum_eq_single i]
    · simp
    · intro u _ ui; simp [Ne.symm ui]
    simp
  rw [sub_eq_add_neg,← neg_div,← z]
  refine le_trans (b := avg (fun u v => 2+g u v)) (avg_mono ?_) ?_
  · intro u v _
    unfold g
    split
    · obtain ⟨rfl,rfl⟩ := ‹i = u ∧ j = v›
      exact hit
    simpa using cap u v
  rw [avg_add,avg_const hn]

/-- Each step has a specific pair that amplifies the bonus by n^4.
This converts the adaptive forcing sequence into a one-step contraction. -/
lemma contract (hn : 2 ≤ n) {s : Finset (V n)} (hs : s.card = 2*r) (A : Rule n)
    (p : Past n) (x : State n) (D : ℕ) (hd : height x ≤ D) :
    advance A (remain s r) p x D ≤ exp (-chance n r)*remain s r p x D := by
  by_cases dr : D < r
  · have hx := hd.trans_lt dr
    obtain ⟨i,hi,j,hj,ij,e⟩ := equal_pair x hx hs
    obtain ⟨bl,bu,bo⟩ := bonus_cap hn hs hx
    have np : (2:ℝ) ≤ n := by exact_mod_cast hn
    let y := step A p x i j
    have a : pool s y = pool s x + 2 := by
      unfold y step
      split
      · exact pool_grow x hi hj ij e
      exact pool_grow x hj hi ij.symm e.symm
    have b : bonus s r y = (n:ℝ)^4 * bonus s r x := by
      unfold bonus
      rw [a,show (n:ℝ)^4 = exp (4*log n) by
        rw [show (4:ℝ) = ↑(4:ℕ) by norm_num,exp_nat_mul,exp_log (by linarith : 0 < (n:ℝ))],
        ← exp_add]
      congr 1
      ring
    unfold advance
    refine le_trans (one_draw hn ij (b := (n:ℝ)^4*bonus s r x) ?_ ?_) ?_
    · intro u v
      dsimp only [remain]
      split
      · exact sub_le_self _ (exp_pos _).le
      norm_num
    · change (if max D (height y) < r then 2-bonus s r y else 0) ≤ _
      rw [b]
      split <;> linarith
    simp only [remain,ite_eq_left dr]
    have bp : 0 ≤ bonus s r x := (exp_pos _).le
    have l : 3*bonus s r x ≤ (n:ℝ)^4*bonus s r x/((n:ℝ)*(n-1)) := by
      rw [le_div_iff₀ (mul_pos (by linarith : (0:ℝ)<n) (by linarith))]
      have pow : 3*(n:ℝ)*(n-1) ≤ (n:ℝ)^4 := by
        nlinarith [mul_nonneg (by nlinarith : 0 ≤ (n:ℝ)^2-3) (sq_nonneg (n:ℝ))]
      nlinarith only [mul_le_mul_of_nonneg_right pow bp]
    have cp : 0 ≤ chance n r := (exp_pos _).le
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp _) (by linarith : 0 ≤ 2-bonus s r x))
    nlinarith
  simp only [remain,ite_eq_right dr,mul_zero]
  apply avg_cap hn
  intro i j _
  dsimp only [remain]
  rw [ite_eq_right (not_lt.mpr ((le_of_not_gt dr).trans (le_max_left _ _)))]

theorem survive (hn : 2 ≤ n) (fit : 2*r ≤ n) (T : ℕ) (A : Rule n) :
    value T (below r) A ≤ 2*exp (-(T:ℝ)*chance n r) := by
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq
    (show 2*r ≤ (univ : Finset (V n)).card by simpa [V])
  have bound (t : ℕ) : walk A t (remain s r) ≤ 2*exp (-(t:ℝ)*chance n r) := by
    induction t with
    | zero =>
      simp only [walk,Function.iterate_zero_apply,remain,Nat.cast_zero,neg_zero,zero_mul,exp_zero,mul_one]
      split
      · exact sub_le_self _ (exp_pos _).le
      norm_num
    | succ t ih =>
      rw [last]
      refine le_trans (walk_mono (contract hn hs A)) ?_
      rw [walk_mul]
      refine (mul_le_mul_of_nonneg_left ih (exp_pos _).le).trans_eq ?_
      rw [mul_left_comm,← exp_add,Nat.cast_succ]
      congr 2
      ring
  rw [as_walk]
  apply le_trans _ (bound T)
  apply walk_mono
  intro p x D hd
  simp only [below,Nat.cast_lt,remain]
  split
  · have z := (bonus_cap hn hs (hd.trans_lt (by assumption))).2.2
    linarith
  exact le_rfl

end Carpool
