# The worst imbalance in random carpooling

Sri Nesan · 26 December 2026

Two people share a ride. Give the driving duty to whoever has the lower balance, where a balance is the number of times driven minus the number of times ridden along. How far from zero can anyone's balance get if we follow this rule for many rounds, with random pairs? **We find the order of the worst balance in a wide range of rounds. No other rule does better by more than a constant factor**, not even one that uses chance or knows the number of rounds.

[Read the paper](paper.pdf) · [Source](paper.tex) · [Proof guide and references](AUDIT.md) · [Formal statement](lean/Statement.lean)

## Result

Start all balances at zero. In each round draw an unordered pair of different people uniformly and independently. The driver gains one and the passenger loses one. Let $D_T$ be the largest absolute balance over all people and all times through round $T$. Put

$$\Lambda=\log\log n+\left(\frac{\log T}{\log n}\right)^{1/3}.$$

Fix $0<\varepsilon\le1$. There is a number $N_\varepsilon$ such that the following holds for all $n\ge N_\varepsilon$ and all integers $T$ with $n\le T\le\exp(n^{3-\varepsilon})$.

* Greedy gives the duty to the lower balance. With any tie rule that does not depend on future pairs, $D_T\le(12800/\varepsilon+9)\Lambda$ with probability at least $1-1/n^2$, and $\mathbb E D_T\le(12800/\varepsilon+9)\Lambda$.
* Every online rule, even a randomized rule that knows $T$, has $D_T\ge\Lambda/128$ with probability at least $1-1/n$, and $\mathbb E D_T\ge\Lambda/128$.

The same bounds hold for every $n\ge3$ in this range of $T$, with two other positive constants that depend only on $\varepsilon$. The number $N_\varepsilon$ is not computed, so the theorem says nothing numerical about small groups.

This answers [Wengiel's Question 4, 25 October 2026](https://arxiv.org/pdf/2610.34410v1#page=75) with yes. For each fixed $c_0>0$, all $n\ge3$ and $n\le T\le e^{c_0n}$, the smallest possible $\mathbb E D_T$ lies between two positive multiples of $\Lambda$ that depend only on $c_0$. From some $n$ on, the multiples $1/128$ and $12809$ suffice, and greedy stays below the upper one.

## Why pairwise differences help

Greedy compares the two balances in the car. Shifting every balance by the same amount would leave the comparison unchanged. The proof therefore tracks the cost of all pairwise differences. Within each triple the three possible draws can be averaged together. This gives an exponential estimate even when one of the draws would raise the cost. Because the balances sum to zero, a bound on differences also controls the distances from zero.

Section 4 of the paper turns this estimate into a bound on how many people can be far from balance. Section 5 shows that a large imbalance would require many earlier large balances. Section 6 proves the two lower bounds using isolated pairs and repeated draws of equal balances.

## Check it yourself

**1. Read one file, [lean/Statement.lean](lean/Statement.lean).** It has all definitions and the three claims `LargeN`, `AllN` and `Question4`. Compare them with Theorem 1 and Corollary 2 of the paper. This is the part Lean cannot do for you.

**2. Let Lean check the proof.** You need Git, curl, the Lean installer [elan](https://github.com/leanprover/elan), about 12 GB of free disk space and 8 GB of memory. In a terminal, in this folder:

```sh
cd lean
lake exe cache get
lake build
```

The first command inside `lean` fetches the right version of Lean and a compiled copy of the library Mathlib, several gigabytes in all. The second checks our proof. That took about two minutes on one processor core. If memory runs short, use `LEAN_NUM_THREADS=1 lake build`.

The output should contain these three lines, each after a prefix such as `info: Carpool.lean:47:0:`, and end with `Build completed successfully`:

```text
'RandomCarpool.largeN' depends on axioms: [propext, Classical.choice, Quot.sound]
'RandomCarpool.allN' depends on axioms: [propext, Classical.choice, Quot.sound]
'RandomCarpool.question4' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are the three standard axioms of Lean and Mathlib. An unfinished proof would show the word `sorryAx` here.

**3. Run the numbers.** `python3 verify.py` needs only Python 3. It takes one to two minutes and tests the inequalities of the paper on finite examples. These are tests and prove nothing.

Lean has checked everything stated under Result, with both bounds, the probabilities and the expectations. Its proof shares Lemma 2 with the paper and otherwise takes a different route, described in [AUDIT.md](AUDIT.md).

## Files

| File | What it is |
|---|---|
| [paper.pdf](paper.pdf), [paper.tex](paper.tex) | The paper and its source |
| [lean/Statement.lean](lean/Statement.lean) | The definitions and the claims in Lean |
| [lean/Carpool.lean](lean/Carpool.lean), [lean/Carpool](lean/Carpool) | The Lean proof |
| [AUDIT.md](AUDIT.md) | What was checked and how, a guide to the proof, sources |
| [verify.py](verify.py) | Numerical tests of single steps |

To rebuild the PDF run `pdflatex paper.tex` twice, or use any other LaTeX program.

## Who did what

OpenAI’s GPT-6.3 Astra found the proofs and wrote the Lean proofs. Anthropic’s Claude Opus 5.6 wrote the paper and the last Lean files, which state the results and pass to randomized rules and to all $n\ge3$. Sri Nesan ran the project and takes responsibility for the paper. No mathematician has refereed it yet.

Code is under the MIT License. The paper and the explanatory text are under CC BY 4.0. See [LICENSE](LICENSE).
