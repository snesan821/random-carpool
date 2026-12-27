# What was checked, and how

26 December 2026 · Sri Nesan

| What | How | Result |
|---|---|---|
| Theorem 1 and Corollary 2, with the probabilities and the expectations | Proved in Lean 4.34.1 with Mathlib. `lake build` in the folder `lean` | No errors, no warnings. Axioms `propext`, `Classical.choice`, `Quot.sound` |
| The compiled Lean proof | Every one of our modules replayed by `leanchecker`, the checker that comes with Lean | No errors |
| That the Lean statements say what the paper says | Compared by AI models. Short enough to compare yourself | Agree |
| The written proof | Read critically by AI models after it was written | Corrections applied. No gap known |
| The better factors $1600/\varepsilon+2$ and $1/7$ of the written proof | By hand | **Not in Lean** |
| Single steps, in numbers | `python3 verify.py` | All checks pass |
| That the answer is new | An AI assistant searched the public web, arXiv and the 2026 proceedings on 27 December 2026 and found no earlier answer. The author of the question can judge this better than we can | **Not certain** |
| The paper as a whole | Refereeing by a mathematician | Not done |

**How the build was tested.** The project was copied to an empty folder and built with one thread, without network access and with at most 7 GB of memory. The compiled Mathlib was already on the machine at the commit given in `lake-manifest.json`. The download by `lake exe cache get` was therefore not part of the test. To repeat the replay after the build, run `lake env leanchecker Statement` in the folder `lean`. Add the module names, for example `Carpool.Energy`, to replay those as well.

## Reading the estimates

| Result | Role in the proof |
|---|---|
| Lemma 1 | Bounds a crossing up to and including the stopping time. Used for the pair potential, the excess above a level, and the squared excess. |
| Lemma 2 | Averages a one-step exponential estimate over triples of people. |
| (6)–(9) | Bound a single jump and pass from differences to balances, then to a bound valid up to the first hit. |
| Lemma 3 | Uses that bound directly for long horizons. For shorter horizons, iterates a bound on the number of people above successive levels. |
| Lemma 4 | Shows that first reaching height $R$ requires an earlier large sum of squared excesses. Also gives the deterministic cap $n-1$. |
| Theorem 1, upper bounds | Applies (11) before the first hit or population violation. Lemmas 3 and 4 complete the probability estimate. The cap gives the expectation estimate. |
| Theorem 1, lower bounds | Isolated pairs force the doubly logarithmic term. Blocks of equal-balance draws force the cube-root term on histories that have not yet reached the target. |
| Corollary 2 | Takes $\varepsilon=1$ for $n\ge c_0$ and handles smaller $n$ with the first draw and the cap. |

## Paper and formal statement

| Paper | [Statement.lean](lean/Statement.lean) |
|---|---|
| Balances, driver and passenger | `Balances`, `ride` |
| Uniform unordered pair, independent rounds | `meanPair`, `meanFrom`, exact finite averages over the pairs $i\lt j$ |
| $D_T$, times from $0$ to $T$ | the record `D` in `meanFrom`, starting at zero in `meanPay` |
| Online rule that may know $n$ and $T$ | `Rule`, chosen after `n` and `T` |
| Private random bits | `RandomRule`, any probability space |
| Greedy with any tie rule independent of future pairs | `IsGreedy` |
| Optimal prefix discrepancy | `optimum` |
| Theorem 1(a) | `LargeN` |
| Theorem 1(b) | `AllN` |
| Corollary 2 | `Question4` |

## The route of the formal proof

| Files in [lean/Carpool](lean/Carpool) | Content |
|---|---|
| Triple, Drift, Average, Potential | Lemma 2 of the paper |
| Model, Basic | Ordered draws, and a sum of exponentials that pays for every stopping event without conditioning |
| Spread, Initial | From pairwise differences to the first bound on the excess |
| Energy, Population | The sum of squared excesses at each level, and falling bounds on the number of high balances |
| Barrier, Upper | Bounds the sum over every set of $k$ balances by $k(d-k)$, in place of Lemma 4 |
| Finite, Scale, UpperUniform | The choice of the parameters and the constant $12800/\varepsilon+9$ |
| Walk, Forcing, Cube | The cube-root lower bound from the sum of squares over a fixed set of people |
| Birth, Ramp, Short | The doubly logarithmic lower bound from the number of people at each height |
| Uniform | Both bounds together, and all $n\ge3$ |
| Bridge | Unordered pairs, randomized rules and the infimum |

## Earlier work

* [Wengiel, 25 October 2026](https://arxiv.org/abs/2610.34410v1). Question 4 is on p. 75. Equation (7) on p. 18 takes the infimum of the expected prefix maximum. Theorem 1 and Corollary 1 treat the same-sign and random-sign laws. Section 3.3 describes the isolation argument of Altschuler and Tikhomirov. Remark 4 gives the cube-root lower bound for edge orientations up to $e^{c_0n}$. Lemmas 4–6, 11–12 and 14 supply the level, excursion, energy and slope ideas.
* [Bansal, Prabhu, Singla and Sundaram, 18 September 2026](https://arxiv.org/abs/2609.21348v1). Theorem 1.2 gives the short-horizon bound for regular graphs. Lemma 3.3 gives the record-sum inequality. Their introduction and Wengiel's account on pp. 11–12 describe the earlier results of Ajtai et al. (1998).
* [Lei, 30 October 2026](https://arxiv.org/abs/2611.00388v1). Theorem 1.2 controls every sequence fixed in advance, at every horizon. Averaging over independent random inputs gives the same guarantee. At failure probability $n^{-2}$ and $T\ge n$, its threshold has order $(\log T)^{1/3}$. Theorem 1 here uses the independent uniform law to obtain the smaller order $\Lambda$ in its stated range.
