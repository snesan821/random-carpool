import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Lattice.Fold

/-!
The process as the proofs use it. A draw is an ordered pair of different people. Its two orders
are equally likely, and a rule may even look at the order. `Carpool.Bridge` passes to the
unordered pairs and the randomized rules of `Statement`.
-/
noncomputable section
namespace Carpool
open Finset Real

abbrev V (n : ℕ) := Fin n
abbrev State (n : ℕ) := V n → ℤ
abbrev Past (n : ℕ) := List (V n × V n)
abbrev Rule (n : ℕ) := Past n → State n → V n → V n → Bool
variable {n : ℕ}

def avg (g : V n → V n → ℝ) :=
  (∑ i, ∑ j, if i = j then 0 else g i j) / ((n : ℝ)*(n-1))

def give (x : State n) (i j : V n) : State n :=
  fun v => x v + (if v = i then 1 else 0) - (if v = j then 1 else 0)

def step (A : Rule n) (p : Past n) (x : State n) (i j : V n) :=
  if A p x i j then give x i j else give x j i

def greedy (tie : Rule n) : Rule n := fun p x i j =>
  if x i = x j then tie p x i j else decide (x i < x j)

def height (x : State n) := univ.sup (fun i => (x i).natAbs)

/-- Exact finite expectation, with independent fresh draws at each node.
The history is in reverse chronological order. The running record includes time zero. -/
def run (A : Rule n) (pay : ℕ → ℝ) : ℕ → Past n → State n → ℕ → ℝ
  | 0, _, _, D => pay D
  | t+1, p, x, D => avg fun i j =>
      let y := step A p x i j
      run A pay t ((i,j)::p) y (max D (height y))

def value (T : ℕ) (pay : ℕ → ℝ) (A : Rule n) := run A pay T [] 0 0

def scale (n T : ℕ) : ℝ :=
  log (log n) + (log T / log n) ^ ((1:ℝ)/3)

def UpperAt (C δ : ℝ) (n T : ℕ) : Prop :=
  ∀ tie : Rule n,
    value T (fun D => (D : ℝ)) (greedy tie) ≤ C * scale n T ∧
    value T (fun D => if C * scale n T < D then 1 else 0) (greedy tie) ≤ δ

def LowerAt (c δ : ℝ) (n T : ℕ) : Prop :=
  ∀ A : Rule n,
    c * scale n T ≤ value T (fun D => (D : ℝ)) A ∧
    value T (fun D => if (D : ℝ) < c * scale n T then 1 else 0) A ≤ δ

end Carpool
