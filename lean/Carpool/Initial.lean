import Carpool.Spread

noncomputable section
namespace Carpool
open Finset Real Orientation
variable {n r : ℕ} {η : ℝ}

lemma inc_symm (x : State n) (i j : V n) : inc η x i j = inc η x j i := by
  by_cases e : i = j
  · rw [e]
  have d : Orientation.dist (x i) (x j) = Orientation.dist (x j) (x i) := by
    unfold Orientation.dist; omega
  simp only [inc,ite_eq_right e,ite_eq_right (Ne.symm e),own,d,min_comm (x i) (x j),
    max_comm (x i) (x j),rest,erase_right_comm (a := i) (b := j),motion_comm (x i) (x j)]

lemma equiv_inc (x : State n) (i j : V n) (ij : i ≠ j) (h : x i ≤ x j) :
    potential η (give x i j) - potential η x = inc η x i j := by
  rw [← localChange]
  have e : give x i j = Orientation.greedy x i j := by
    funext k
    simp only [give,Orientation.greedy,ite_eq_right ij,ite_eq_left h]
    split_ifs <;> first | omega | grind
  rw [e]

lemma actual_drift (hn : 6 ≤ n) (he : 0 ≤ η) (ht : η ≤ 1/8)
    (A : Rule n) (p : Past n) (x : State n) :
    avg (fun i j => exp (potential η (step (greedy A) p x i j) - potential η x)) - 1 ≤
    6*η - (∑ i, ∑ j, gap η x i j)/(48*(n:ℝ)^2) := by
  have b := Orientation.drift he ht (V := V n) (by simpa [V]) x
  simp only [Fintype.card_fin] at b
  rw [← avg_sub_one (by omega : 2 ≤ n)]
  refine le_trans (b := avg (fun i j => excess (potential η (Orientation.greedy x i j) -
    potential η x))) (avg_mono ?_) ?_
  · intro i j ij
    unfold excess
    rw [localChange]
    rcases oriented A p x i j with ⟨e,l⟩ | ⟨e,l⟩
    · rw [e,equiv_inc _ _ _ ij l]
    rw [e,equiv_inc _ _ _ ij.symm l,inc_symm x j i]
  · refine le_trans (le_of_eq ?_) b
    unfold avg
    congr 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      split
      · subst j; simp [localChange,inc,excess]
      rfl

def threshold (n r : ℕ) := 36864*(n:ℝ)*r^2*seed r

lemma no_drift (hn : 6 ≤ n) (ht : seed r ≤ 1/8) (A : Rule n) (p : Past n)
    (x : State n) (live : Live r x) (h : threshold n r < potential (seed r) x) :
    avg (fun i j => exp (potential (seed r) (step (greedy A) p x i j) -
      potential (seed r) x)) ≤ 1 := by
  have ep : 0 ≤ seed r := (exp_pos _).le
  have b := actual_drift hn ep ht A p x
  have cap (i j : V n) : f (seed r) (Orientation.dist (x i) (x j)) ≤
      (16*(r:ℝ))^2 * gap (seed r) x i j := by
    refine (f_clip ep ht _).trans (mul_le_mul_of_nonneg_right ?_
      (le_min (dNN ep _) zero_le_one))
    apply pow_le_pow_left₀ (by positivity)
    have a := height_le.mp live.1 i
    have c := height_le.mp live.1 j
    exact_mod_cast (by unfold Orientation.dist; omega : Orientation.dist (x i) (x j) ≤ 16*r)
  have a := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => cap i j
  simp only [← mul_sum] at a
  have np : 0 < n := by omega
  unfold threshold potential at h
  rw [Fintype.card_fin,lt_div_iff₀ (by positivity)] at h
  by_contra! big
  have t : (∑ i, ∑ j, gap (seed r) x i j)/(48*(n:ℝ)^2) < 6*seed r := by linarith
  rw [div_lt_iff₀ (by positivity)] at t
  nlinarith only [a,h,mul_le_mul_of_nonneg_left t.le (sq_nonneg (r:ℝ))]

/-- Below the drift threshold use the unconditional moment directly, saving
a separate bound on the maximum jump of the pair potential. -/
lemma initial (hn : 6 ≤ n) (ht : seed r ≤ 1/8) {L : ℝ} (lp : 0 ≤ L) :
    Stopped (Live (n := n) r) (fun x => potential (seed r) x < threshold n r + 1 + L)
      (exp (-L)) := by
  let B := threshold n r
  let H := B+1+L
  let F := fun x : State n => potential (seed r) x
  let W := fun x => if B < F x then exp (F x-H) else 0
  have bp : 0 ≤ B := by unfold B threshold seed; positivity
  have z : F 0 = 0 := by simp [F,potential,Orientation.dist,f]
  have cap (x) : W x ≤ exp (F x-H) := by unfold W; split <;> first | exact le_rfl | positivity
  refine ⟨W,by simp [W,z,not_lt.mpr bp],?_,?_,?_⟩
  · intro x; unfold W; split <;> positivity
  · intro x hx
    have hi : H ≤ F x := le_of_not_gt hx
    rw [show W x = exp (F x-H) by unfold W; rw [ite_eq_left (by unfold H at hi; linarith : B < F x)]]
    exact one_le_exp_iff.mpr (sub_nonneg.mpr hi)
  intro A p x he _
  let D := fun i j => exp (F (step (greedy A) p x i j)-F x)
  have next : avg (fun i j => W (step (greedy A) p x i j)) ≤ exp (F x-H) * avg D := by
    rw [← avg_mul]
    apply avg_mono
    intro i j _
    apply (cap _).trans_eq
    unfold D
    rw [← exp_add]
    congr 1
    ring
  apply next.trans
  by_cases g : B < F x
  · have b : avg D ≤ 1 := no_drift hn ht A p x he g
    simp only [W,ite_eq_left g]
    nlinarith [exp_pos (F x-H),exp_pos (-L)]
  have b : avg D ≤ exp 1 := by
    have d := actual_drift hn (show 0 ≤ seed r from (exp_pos _).le) ht A p x
    have nn : 0 ≤ (∑ i, ∑ j, gap (seed r) x i j)/(48*(n:ℝ)^2) :=
      div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        le_min (dNN (exp_pos _).le _) zero_le_one) (by positivity)
    change avg D - 1 ≤ _ at d
    linarith [add_one_le_exp 1]
  simp only [W,ite_eq_right g,zero_add]
  refine (mul_le_mul_of_nonneg_left b (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  unfold H
  linarith

end Carpool
