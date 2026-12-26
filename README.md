# Forest prefix log-concavity

**Status, 25 December 2026: a complete proof is claimed, not established.** We have a full written argument and a derivation in the Lean proof assistant that relies on compiled computations. Nobody outside the project has read either, so we still treat the problem as open. This page summarises what we have done and where the work stands. The proofs are not posted here yet.

## The problem

A forest is a graph with no cycles. An independent set is a set of vertices, no two of them joined by an edge. For a forest $F$, let $i_k$ be the number of independent sets with $k$ vertices, and let $\alpha$ be the size of the largest one.

> For every finite forest and every $k$ with $1 \le k < \lfloor (2\alpha+1)/3 \rfloor$, is it true that $i_k^2 \ge i_{k-1} i_{k+1}$?

In words: over about the first two-thirds of the sequence, is the square of each count at least the product of its two neighbours? This property is called log-concavity.

The question is Problem 6.3 in V. E. Levit, *Barrier Log-Concavity of Large Forests*, [arXiv:2610.22098](https://arxiv.org/abs/2610.22098). Levit writes the cutoff as $\lceil (2\alpha-1)/3 \rceil$, which is the same number.

**Example.** The path on 7 vertices has counts 1, 7, 15, 10, 1, so $\alpha = 4$ and the question covers $k = 1$ and $k = 2$. Both hold: $49 \ge 15$ and $225 \ge 70$.

**Why stop at two-thirds?** From that point on the sequence is already known never to rise (Levit and Mandrescu, [arXiv:math/0406623](https://arxiv.org/abs/math/0406623)), and the inequality itself can fail there. Kadrawi, Levit, Yosef and Mizrachi found two trees on 26 vertices that break it. In one of them $\alpha = 14$ and the failure is at $k = 13$.

## Why it matters

- It is an open question from a recent preprint, with a short, clean statement.
- It describes the shape of the sequence, not only whether it rises and then falls.
- Levit's preprint reports a proof for all sufficiently large forests, without an explicit size. A complete answer has to cover every forest.
- Together with the Levit and Mandrescu result, a proof would give another route to unimodality: the sequence of every forest rises to a peak and then falls. Proofs of that have already been announced (see Credit).

## Our approach

Choose a random independent set, tuned so that its average size is exactly $k$. Fix one well-chosen independent set in the forest. Once everything outside it is known, its free vertices behave like independent coin flips. The inequality then follows if three quantities stay under control:

- **displacement:** how far the rest of the forest pushes the average off centre;
- **width:** how much the number of free coins varies;
- **vacancy:** how often there are almost no free coins.

The claimed argument gives bounds on these three for every forest and, separately, a statement about coin flips that says how much of each is allowed. The inequality for a forest is not deduced from the inequality for smaller forests.

## Where it stands

**What we claim.** For every finite forest and every $k$ in the range of the question, $i_k^2 \ge i_{k-1} i_{k+1}$, with strict inequality when $k \ge 6$.

"Claimed" means that we have a complete written argument. The reviews so far are internal AI reviews. We have no report from an outside mathematical reader.

**Review update, 25 December 2026.** A second AI system found errors in the written explanation of two numerical boundaries and a calculus step. It found no counterexample to the proposed inequality. The separate program for the largest calculation passed all 170 parts again on the same machine. That repeat does not replace an independent check on another computer.

Every coin has the same bias: the chance that a free vertex is in the random set. For a given forest, the bias rises with $k$. The argument splits into cases, and the first that applies is used:

| Case | How the argument treats it |
|---|---|
| $k = 1$ to $5$ | Direct counting for $k = 1, 2$. For $k = 3, 4, 5$, a computer check of all forests with up to 18 vertices and a counting inequality for larger ones |
| No component has more than two vertices | Newton's inequalities |
| The forest is large compared with $k$ | A counting inequality |
| Coin bias below 1/5 | The coin method, with computer-checked tables |
| Coin bias from 1/5 to about 0.73 | The coin method, with larger tables |
| Coin bias above that | Does not occur in the range of the question |

**The computations.** The argument relies on eleven computations. Eight each have two separately written programs. Of the other three, the largest has a second program, written without sight of the first; its margins are small (about $2 \cdot 10^{-5}$ at the tightest point, a floating-point figure). Another has a second program that works in floating point with a safety margin. The third has one program only. All programs ran on one computer.

**Lean.** The Lean 4 derivation uses Mathlib. An internal reviewer independently translated Problem 6.3 into Lean, and our statement implies that translation. A second check traced the final argument and found no unfinished proof among its dependencies. It did find 1,402 computations made by compiled code (`native_decide`), in addition to the three standard axioms. Replaying the declarations in Lean's kernel did not repeat those computations. We still have to trust the compiler and runtime for their answers.

In particular, for two bounds the Lean argument uses different data from the written argument. The two routes address the same conclusions, but checking one does not check the other's numerical tables.

**What is missing.**

- A reader outside the project. Nothing replaces this.
- A run of the computations on a second computer.
- An independent program covering the full low-bias vacancy check.
- A check of the 1,402 computations that does not depend on compiled code.

**Computer checks of the statement itself.** We found no counterexample among all trees with up to 23 vertices, all forests with up to 20 vertices, and 6,189 test trees with up to 2,500 vertices. Earlier published computations already cover all trees with up to 25 vertices. This is evidence, not proof.

**Overlap with Levit's work.** His preprint contains a proof of the inequality when the forest has at least $2k^2 - 4$ vertices, and it cites a companion preprint, which we have not seen, for the first twelve inequalities.

## Credit

- **The problem** is due to Vadim E. Levit.
- **The method** builds on work on a related question: whether these sequences always rise and then fall. T. Zhang and W. Li announced a proof ([doi:10.5281/zenodo.22999166](https://doi.org/10.5281/zenodo.22999166)), and W. Li, K. Vallier and T. Zhang a second one ([arXiv:2610.07943](https://arxiv.org/abs/2610.07943)). The coin-flip reduction, the choice of the fixed independent set and the idea of bounding these three quantities are due to Zhang and Li. The second paper develops them further. We also use specific steps from it (a variance identity, a product bound for the free vertices, a way of grouping a vertex's children, and the induction behind the width bound), and from the first paper the way the coin-flip kernel is bounded from below. We adapt all of this to a different inequality, and we claim no priority over these authors for any of the method's techniques.
- **Counting the ways to extend an independent set** is a known method, used for example by E. X. Fang, J. Lu, E. Nevo, Y. Yao and H. Zheng ([arXiv:2609.20961](https://arxiv.org/abs/2609.20961)) and in Levit's preprint.

The authors named above have not reviewed or endorsed this work. Any errors are ours.

This is a Xeit AI project. The research is carried out largely by AI agents under human direction.

## Licence

You may use, share and adapt this work, including commercially, as long as you give credit. It is licensed under [Creative Commons Attribution 4.0](LICENSE). Suggested credit: "Forest prefix log-concavity, Xeit AI, https://github.com/Xeit-AI-Inc/forest-prefix-log-concavity".
