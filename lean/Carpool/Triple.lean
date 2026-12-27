import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
namespace Orientation
open Real

def d (η : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => η
  | k+2 => d η (k+1) + min (d η (k+1)) 1 / 64

def f (η : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => f η k + d η (k+1)

def excess (x : ℝ) := exp x - 1

lemma posExp {x : ℝ} (a : 0 ≤ x) (b : x ≤ 1/2) : excess x ≤ 2*x := by
  have h := exp_bound_div_one_sub_of_interval a (by linarith)
  have hh : 1 / (1-x) ≤ 2*x+1 := by
    rw [div_le_iff₀ (by linarith : 0 < 1-x)]
    nlinarith
  unfold excess
  linarith

lemma negExp {x r : ℝ} (a : 0 ≤ r) (b : r ≤ 1) (c : x ≤ -r) :
    excess x ≤ -r/2 := by
  have h := exp_le_exp.mpr c
  rw [exp_neg, ← one_div] at h
  have hh := one_div_le_one_div_of_le (by linarith : 0 < r+1) (add_one_le_exp r)
  have hhh : 1 / (r+1) ≤ 1-r/2 := by
    rw [div_le_iff₀ (by linarith : 0 < r+1)]
    nlinarith
  unfold excess
  linarith

lemma zeroExp {x : ℝ} (h : x ≤ 0) : excess x ≤ 0 :=
  sub_nonpos.mpr (exp_le_one_iff.mpr h)

variable {η : ℝ}

lemma dNN (he : 0 ≤ η) (s : ℕ) : 0 ≤ d η s := by
  induction s with
  | zero => exact le_rfl
  | succ s ih =>
    cases s with
    | zero => exact he
    | succ s =>
      rw [d]
      exact add_nonneg ih (div_nonneg (le_min ih zero_le_one) (by norm_num))

lemma dMono (he : 0 ≤ η) : Monotone (d η) := by
  apply monotone_nat_of_le_succ
  intro k
  cases k with
  | zero => exact he
  | succ k =>
    change d η (k+1) ≤ d η (k+1) + min (d η (k+1)) 1 / 64
    exact le_add_of_nonneg_right (div_nonneg (le_min (dNN he _) zero_le_one) (by norm_num))

lemma nextD (η : ℝ) {s : ℕ} (hs : 0 < s) :
    d η (s+1) = d η s + min (d η s) 1 / 64 := by
  cases s with
  | zero => omega
  | succ => rfl

lemma tied (he : 0 ≤ η) (ht : η ≤ 1/8) {s : ℕ} (hs : 0 < s) :
    excess (d η (s+1) - d η s) + excess (η-d η s) + excess (η-d η s)
      ≤ 12*η - min (d η s) 1/8 := by
  let m := min (d η s) 1
  have h : η ≤ m := le_min (dMono he (show 1 ≤ s from hs)) (by linarith)
  have hm : m ≤ 1 := min_le_right _ _
  have hb : m ≤ d η s := min_le_left _ _
  have e := negExp (r := m-η) (x := η-d η s) (by linarith) (by linarith) (by linarith)
  have z := posExp (x := m/64) (by linarith) (by linarith)
  rw [nextD η hs, add_sub_cancel_left]
  change excess (m/64) + _ + _ ≤ 12*η-m/8
  linarith

lemma separated (he : 0 ≤ η) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    excess (-d η a - d η b) + excess (d η (b+1) - d η (a+b)) +
      excess (d η (a+1) - d η (a+b)) ≤ 12*η - min (d η (a+b)) 1/8 := by
  let m := min (d η (a+b)) 1
  have h : 0 ≤ m := le_min (dNN he _) zero_le_one
  have hm : m ≤ 1 := min_le_right _ _
  have hs : m ≤ d η (a+b) := min_le_left _ _
  have e₁ := zeroExp (sub_nonpos.mpr (dMono he (show b+1 ≤ a+b by omega)))
  have e₂ := zeroExp (sub_nonpos.mpr (dMono he (show a+1 ≤ a+b by omega)))
  have h₁ := dNN he a
  have h₂ := dNN he b
  have hz := zeroExp (show -d η a - d η b ≤ 0 by linarith)
  change _ ≤ 12*η-m/8
  by_cases g : d η (b+1) ≤ d η (a+b)/2
  · have := negExp (x := d η (b+1) - d η (a+b)) (r := m/2)
      (by linarith) (by linarith) (by linarith)
    linarith
  · rw [nextD η hb] at g
    have hx : m/3 ≤ d η b := by linarith [min_le_left (d η b) 1]
    have := negExp (x := -d η a - d η b) (r := m/3)
      (by linarith) (by linarith) (by linarith)
    linarith
end Orientation
