import Carpool.Energy

noncomputable section
namespace Carpool
open Finset Real
variable {n : ℕ}

/-- Keep both signs of every small subset below a parabola.
At the outermost rank one uses either zero total or an energy estimate. -/
def Cut (d : ℕ) (x : State n) (s : Finset (V n)) :=
  (∑ i ∈ s, x i) ≤ (s.card : ℤ) * (d - (s.card : ℤ))
def Walls (m d : ℕ) (x : State n) :=
  ∀ s : Finset (V n), s.card < m → Cut d x s ∧ Cut d (-x) s

lemma walls_zero {m d : ℕ} (h : m ≤ d) : Walls m d (0 : State n) := by
  intro s hs
  suffices Cut d (0 : State n) s by simpa using this
  simp only [Cut,Pi.zero_apply,sum_const_zero]
  exact mul_nonneg (by positivity) (by omega)

lemma walls_height {m d : ℕ} {x : State n} (hm : 2 ≤ m) (h : Walls m d x) :
    height x < d ∨ n = 0 := by
  by_cases e : n = 0
  · exact .inr e
  obtain ⟨i⟩ := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero e)
  have b (v : V n) := h {v} (by rw [card_singleton]; omega)
  simp [Cut] at b
  have := b i
  left
  have g : height x ≤ d-1 := height_le.mpr (fun v => by have := b v; omega)
  omega

lemma cut_step {m d : ℕ} {x : State n} {i j : V n} (lt : x i ≤ x j)
    (h : ∀ s : Finset (V n), s.card ≤ m → Cut d x s) (s : Finset (V n)) (hs : s.card < m) :
    Cut d (give x i j) s := by
  have old := h s hs.le
  unfold Cut at old ⊢
  simp only [give, sum_sub_distrib,sum_add_distrib,sum_ite_eq']
  split_ifs with hi hj hj
  · omega
  · have a := card_erase_add_one hi
    have b := card_insert_of_notMem hj
    have l := h (s.erase i) (by omega)
    have r := h (insert j s) (by omega)
    unfold Cut at l r
    rw [sum_insert hj,b] at r
    have w := sum_erase_add s x hi
    have eq : ((s.erase i).card : ℤ) = (s.card:ℤ)-1 := by omega
    rw [eq] at l
    push_cast at r
    nlinarith
  · omega
  · omega

lemma walls_next {m d : ℕ} {x : State n} (A : Rule n) (p : Past n) (i j : V n)
    (h : Walls m d x)
    (edge : ∀ s : Finset (V n), s.card = m → Cut d x s ∧ Cut d (-x) s) :
    Walls m d (step (greedy A) p x i j) := by
  have all (s : Finset (V n)) (l : s.card ≤ m) : Cut d x s ∧ Cut d (-x) s :=
    l.eq_or_lt.elim (edge s) (h s)
  have move {v w : V n} (l : x v ≤ x w) : Walls m d (give x v w) := by
    have neg : -give x v w = give (-x) w v := by
      funext u
      simp only [Pi.neg_apply,give]
      ring
    intro s hs
    rw [neg]
    exact ⟨cut_step l (fun t ht => (all t ht).1) s hs,
      cut_step (neg_le_neg l) (fun t ht => (all t ht).2) s hs⟩
  rcases oriented A p x i j with ⟨e,b⟩|⟨e,b⟩ <;> rw [e] <;> exact move b

lemma all_edge {x : State n} (h : ∑ i, x i = 0) (s : Finset (V n)) (hs : s.card = n) :
    Cut n x s ∧ Cut n (-x) s := by
  have e : s = univ := eq_of_subset_of_card_le (subset_univ _) (by simp [V,hs])
  subst s
  simp [V,Cut,h]

lemma energy_edge (r : ℕ) {x : State n} (h : energy (4*r) x ≤ (r:ℝ)^3)
    (s : Finset (V n)) (hs : s.card = r) :
    Cut (8*r) x s ∧ Cut (8*r) (-x) s := by
  have sq : ∑ i ∈ s, sqOver (4*r) (x i) ≤ (r:ℝ)^3 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans h
  have one (y : State n) (p : ∀ i, y i ≤ ((x i).natAbs : ℤ)) : Cut (8*r) y s := by
    have lin (i : V n) : 2*(r:ℝ) * (y i : ℝ) ≤ sqOver (4*r) (x i) + 9*(r:ℝ)^2 := by
      have l : (y i : ℝ) ≤ over (4*r) (x i) + 4*r := by
        unfold over
        exact_mod_cast (by have := p i; omega :
          y i ≤ (((x i).natAbs - 4*r : ℕ) : ℤ) + 4*(r:ℤ))
      unfold sqOver
      nlinarith [sq_nonneg (over (4*r) (x i) - r)]
    have a := sum_le_sum (s := s) (fun i _ => lin i)
    rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,hs] at a
    unfold Cut
    rw [hs]
    by_cases z : r = 0
    · simp [card_eq_zero.mp (hs.trans z),z]
    have rp : 0 < (r:ℝ) := by positivity
    have t : (∑ i ∈ s, (y i:ℝ)) ≤ r * (8*(r:ℝ)-r) := by
      apply le_of_mul_le_mul_left _ rp
      nlinarith only [a,sq,pow_pos rp 3]
    push_cast
    exact_mod_cast t
  exact ⟨one x (fun i => by omega),one (-x) (fun i => by simp only [Pi.neg_apply]; omega)⟩

end Carpool
