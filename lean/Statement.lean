import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The worst imbalance in random carpooling: definitions and claims

This file uses only Mathlib. It says what is proved. The proofs of the three claims at the end,
`LargeN`, `AllN` and `Question4`, are the theorems with the same names in `Carpool.lean`.

The question (Wengiel, arXiv 2610.34410v1, page 75, Question 4): "For arrivals e_i − e_j with a
uniformly random pair {i, j}, is the optimal prefix discrepancy of order
log log n + (log T / log n)^(1/3) for n ≤ T ≤ e^{cn}?"
By (7) on page 18 there, the optimal prefix discrepancy is the infimum of the expected worst
imbalance over all online algorithms, which may use private randomness and may know `T`.

Notation

* `Fin n` is the set of `n` people, and `n`, `T` are natural numbers.
* `(n : ℝ)` reads a natural number as a real number.
* `log`, `exp` and `^` are the natural logarithm, the exponential function and the power.
-/

noncomputable section
namespace RandomCarpool
open Finset Real MeasureTheory

/-! ## Rides -/

/-- Everybody's balance: the number of times they drove minus the number of times they rode. -/
abbrev Balances (n : ℕ) := Fin n → ℤ

/-- The pairs drawn so far, the latest one first. A pair `{i, j}` is written `(i, j)` with
`i < j`. -/
abbrev Past (n : ℕ) := List (Fin n × Fin n)

/-- A deterministic online rule. It sees the pairs drawn so far, the balances and the pair
`i < j` drawn now. The answer `true` makes `i` drive, `false` makes `j` drive. A rule is chosen
for given `n` and `T`, so it may depend on both. -/
abbrev Rule (n : ℕ) := Past n → Balances n → Fin n → Fin n → Bool

variable {n : ℕ}

/-- The balances after one ride: the driver gains one and the passenger loses one. -/
def ride (x : Balances n) (driver passenger : Fin n) : Balances n :=
  fun k => x k + (if k = driver then 1 else 0) - (if k = passenger then 1 else 0)

/-- The balances after the pair `i < j` has been drawn and the rule has decided. -/
def next (A : Rule n) (past : Past n) (x : Balances n) (i j : Fin n) : Balances n :=
  if A past x i j then ride x i j else ride x j i

/-- Greedy: the person with the lower balance drives. Ties are decided by the rule `tie`. -/
def greedy (tie : Rule n) : Rule n := fun past x i j =>
  if x i = x j then tie past x i j else decide (x i < x j)

/-- The largest absolute balance. -/
def largest (x : Balances n) : ℕ := univ.sup fun i => (x i).natAbs

/-- The mean over a uniformly random pair `i < j`. There are `n(n-1)/2` pairs. -/
def meanPair (g : Fin n → Fin n → ℝ) : ℝ :=
  (∑ i, ∑ j, if i < j then g i j else 0) / ((n : ℝ) * (n - 1) / 2)

/-- The mean of `pay D` after `t` more rides with independent uniform pairs. Here `D` is the
largest absolute balance seen so far. -/
def meanFrom (A : Rule n) (pay : ℕ → ℝ) : ℕ → Past n → Balances n → ℕ → ℝ
  | 0, _, _, D => pay D
  | t + 1, past, x, D => meanPair fun i j =>
      meanFrom A pay t ((i, j) :: past) (next A past x i j) (max D (largest (next A past x i j)))

/-- The mean of `pay D_T`, where `D_T` is the largest absolute balance of any person at any time
from `0` to `T`. All balances start at zero. -/
def meanPay (A : Rule n) (T : ℕ) (pay : ℕ → ℝ) : ℝ := meanFrom A pay T [] 0 0

/-! ## Private randomness -/

/-- A randomized online rule: a deterministic rule picked by a random point `ω` of any
probability space, independently of the pairs. -/
structure RandomRule (n : ℕ) where
  Ω : Type
  events : MeasurableSpace Ω
  P : Measure Ω
  total : IsProbabilityMeasure P
  rule : Ω → Rule n
  measurable : ∀ past x i j, Measurable fun ω => rule ω past x i j

/-- The mean of `pay D_T` over the private randomness and the pairs. -/
def RandomRule.mean (R : RandomRule n) (T : ℕ) (pay : ℕ → ℝ) : ℝ :=
  letI := R.events
  ∫ ω, meanPay (R.rule ω) T pay ∂R.P

/-- The expected worst imbalance `E D_T`. -/
def RandomRule.expected (R : RandomRule n) (T : ℕ) : ℝ := R.mean T fun D => D

open Classical in
/-- The probability that `D_T` has the property `bad`. -/
def RandomRule.prob (R : RandomRule n) (T : ℕ) (bad : ℕ → Prop) : ℝ :=
  R.mean T fun D => if bad D then 1 else 0

/-- `R` is greedy: every rule it may pick is greedy with some way to decide ties. The way may be
random and may depend on the past, not on future pairs. -/
def RandomRule.IsGreedy (R : RandomRule n) : Prop := ∀ ω, ∃ tie, R.rule ω = greedy tie

/-- The optimal prefix discrepancy: the infimum of `E D_T` over all online rules. -/
def optimum (n T : ℕ) : ℝ := sInf (Set.range fun R : RandomRule n => R.expected T)

/-! ## The claims -/

/-- The scale `Λ(n,T) = log log n + (log T / log n)^(1/3)`. -/
def scale (n T : ℕ) : ℝ := log (log n) + (log T / log n) ^ ((1 : ℝ) / 3)

/-- Greedy has `E D_T ≤ C Λ`, and `D_T > C Λ` has probability at most `q`. -/
def Upper (C q : ℝ) (n T : ℕ) : Prop := ∀ R : RandomRule n, R.IsGreedy →
  R.expected T ≤ C * scale n T ∧ R.prob T (fun D => C * scale n T < D) ≤ q

/-- Every online rule has `E D_T ≥ c Λ`, and `D_T < c Λ` has probability at most `q`. -/
def Lower (c q : ℝ) (n T : ℕ) : Prop := ∀ R : RandomRule n,
  c * scale n T ≤ R.expected T ∧ R.prob T (fun D => (D : ℝ) < c * scale n T) ≤ q

/-- **Theorem 1(a), explicit constants.** For every `0 < ε ≤ 1` there is an `N` such that for all
`n ≥ N` and `n ≤ T ≤ exp(n^(3-ε))`, greedy stays below `(12800/ε + 9) Λ` except with probability
`1/n²`, no online rule stays below `Λ/128` except with probability `1/n`, and both bounds hold for
the expectation. -/
def LargeN : Prop := ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ N : ℕ, ∀ n T : ℕ,
  N ≤ n → n ≤ T → (T : ℝ) ≤ exp ((n : ℝ) ^ (3 - ε)) →
    Upper (12800 / ε + 9) (1 / (n : ℝ) ^ 2) n T ∧ Lower (1 / 128) (1 / n) n T

/-- **Theorem 1(b), all group sizes.** The same bounds hold for every `n ≥ 3`, with two positive
constants that depend only on `ε`. -/
def AllN : Prop := ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n T : ℕ,
  3 ≤ n → n ≤ T → (T : ℝ) ≤ exp ((n : ℝ) ^ (3 - ε)) →
    Upper C (1 / (n : ℝ) ^ 2) n T ∧ Lower c (1 / n) n T

/-- **Corollary 2, the printed question.** Fix `a > 0`. For `n ≥ 3` and `n ≤ T ≤ exp(a n)` the
optimal prefix discrepancy lies between two positive multiples of `Λ` that depend only on `a`.
From some `n` on, the multiples `1/128` and `12809` suffice, and greedy attains the upper one. -/
def Question4 : Prop := ∀ a : ℝ, 0 < a →
  (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n T : ℕ, 3 ≤ n → n ≤ T → (T : ℝ) ≤ exp (a * n) →
    c * scale n T ≤ optimum n T ∧ optimum n T ≤ C * scale n T) ∧
  ∃ N : ℕ, ∀ n T : ℕ, N ≤ n → n ≤ T → (T : ℝ) ≤ exp (a * n) →
    1 / 128 * scale n T ≤ optimum n T ∧ optimum n T ≤ 12809 * scale n T ∧
    Upper 12809 (1 / (n : ℝ) ^ 2) n T

end RandomCarpool
