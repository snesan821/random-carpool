import Carpool.Triple

noncomputable section
namespace Orientation
open Real
variable {η : ℝ}

def dist (x y : ℤ) := (x-y).natAbs
def motion (η : ℝ) (x y z : ℤ) :=
    (f η (dist (min x y + 1) z) - f η (dist x z)) +
    (f η (dist (max x y - 1) z) - f η (dist y z))

lemma motion_comm (x y z : ℤ) : motion η x y z = motion η y x z := by
  unfold motion
  rw [min_comm x, max_comm x]
  ring

lemma fall {s t : ℕ} (h : t+1=s) : f η t - f η s = -d η s := by
  subst s
  rw [show f η (t+1) = f η t + d η (t+1) from rfl]
  ring

lemma rise {s t : ℕ} (h : t=s+1) : f η t - f η s = d η (s+1) := by
  subst t
  rw [show f η (s+1) = f η s + d η (s+1) from rfl]
  ring

lemma leftOutside {x y z : ℤ} (h : x ≤ y) (l : y < z) :
    motion η x y z = d η (dist y z + 1) - d η (dist x z) := by
  unfold motion
  rw [min_eq_left h, max_eq_right h, fall (by unfold dist; omega),
    rise (by unfold dist; omega)]
  ring

lemma rightOutside {x y z : ℤ} (h : y ≤ z) (l : x < y) :
    motion η y z x = d η (dist x y + 1) - d η (dist x z) := by
  unfold motion
  rw [min_eq_left h, max_eq_right h, rise (by unfold dist; omega),
    fall (by unfold dist; omega), show dist y x = dist x y by unfold dist; omega,
    show dist z x = dist x z by unfold dist; omega]
  ring

lemma between {x y z : ℤ} (h : x < y) (l : y < z) :
    motion η x z y = -d η (dist x y) - d η (dist y z) := by
  unfold motion
  rw [min_eq_left (h.trans l).le, max_eq_right (h.trans l).le, fall (by unfold dist; omega),
    fall (by unfold dist; omega), show dist z y = dist y z by unfold dist; omega]
  ring

lemma atLo {x z : ℤ} (h : x < z) :
    motion η x z x = η - d η (dist x z) := by
  unfold motion
  rw [min_eq_left h.le, max_eq_right h.le, rise (by unfold dist; omega),
    fall (by unfold dist; omega), show dist z x = dist x z by unfold dist; omega,
    show dist x x = 0 by unfold dist; omega]
  change η + -d η (dist x z) = _
  ring

lemma atHi {x z : ℤ} (h : x < z) :
    motion η x z z = η - d η (dist x z) := by
  unfold motion
  rw [min_eq_left h.le, max_eq_right h.le, fall (by unfold dist; omega),
    rise (by unfold dist; omega), show dist z z = 0 by unfold dist; omega]
  change -d η (dist x z) + η = _
  ring

def tri (η : ℝ) (x y z : ℤ) :=
  excess (motion η x y z) + excess (motion η y z x) + excess (motion η z x y)

lemma sortedTriple (he : 0 ≤ η) (ht : η ≤ 1/8)
    {x y z : ℤ} (a : x ≤ y) (b : y ≤ z) :
    tri η x y z ≤ 12*η - min (d η (dist x z)) 1/8 := by
  unfold tri
  rw [motion_comm z x]
  rcases a.eq_or_lt with rfl | a <;> rcases b.eq_or_lt with rfl | b
  · have same : motion η x x x = 2*η := by
      unfold motion
      rw [min_self, max_self, rise (by unfold dist; omega), rise (by unfold dist; omega),
        show dist x x = 0 by unfold dist; omega]
      change η + η = _
      ring
    rw [same, show dist x x = 0 by unfold dist; omega, d, min_eq_left zero_le_one]
    linarith [posExp (x := 2*η) (by linarith) (by linarith)]
  · rw [leftOutside le_rfl b, atLo b]
    exact tied he ht (by unfold dist; omega)
  · rw [rightOutside le_rfl a, atHi a]
    linarith [tied he ht (show 0 < dist x y by unfold dist; omega)]
  · rw [leftOutside a.le b, rightOutside b.le a, between a b,
        show dist x z = dist x y + dist y z by unfold dist; omega]
    linarith [separated he (show 0 < dist x y by unfold dist; omega)
        (show 0 < dist y z by unfold dist; omega)]

lemma rotate (x y z : ℤ) : tri η x y z = tri η y z x := by unfold tri; ring
lemma flip (x y z : ℤ) : tri η x y z = tri η y x z := by
  unfold tri
  rw [motion_comm x y, motion_comm y z, motion_comm z x]
  ring

lemma triple (he : 0 ≤ η) (ht : η ≤ 1/8) (x y z : ℤ) :
    tri η x y z ≤ 12*η - min (d η (dist x y)) 1/8 := by
  have sorted {i j k : ℤ} (a : i ≤ j) (b : j ≤ k) (c : dist x y ≤ dist i k) :
      tri η i j k ≤ 12*η - min (d η (dist x y)) 1/8 := by
    have := min_le_min_left (1 : ℝ) (dMono he c)
    rw [min_comm 1, min_comm 1] at this
    linarith [sortedTriple he ht a b]
  rcases le_total x y with h|h
  · rcases le_total y z with l|l
    · exact sorted h l (by unfold dist; omega)
    rcases le_total x z with k|k
    · rw [rotate, flip, rotate, rotate]
      exact sorted k l (by unfold dist; omega)
    · rw [rotate, rotate]
      exact sorted k h (by unfold dist; omega)
  · rw [flip]
    rcases le_total x z with l|l
    · exact sorted h l (by unfold dist; omega)
    rcases le_total y z with k|k
    · rw [rotate, flip, rotate, rotate]
      exact sorted k l (by unfold dist; omega)
    · rw [rotate, rotate]
      exact sorted k h (by unfold dist; omega)
end Orientation
