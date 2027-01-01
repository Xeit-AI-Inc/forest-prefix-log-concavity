# Forest prefix log-concavity

**Status, 1 January 2027: a complete proof is claimed, not established.** We have a full written argument, and the Lean proof assistant has verified a formal version of it using only Lean's three standard axioms. **The [31 December Lean release](lean/README.md) includes the nine-comparison argument and the cubic identity.** No mathematician outside the project has reviewed the proof yet, so we still treat the problem as open. This page summarises what we have done and where the work stands. The written proof is not posted here yet.

**Research update.** We are testing a shorter explanation of the last step. The [binomial curvature note](research/curvature.md) explains why the same argument might work at several scales. A shorter Pascal cutoff reduced the number of medium interval tests by 40.8%, but saved only 6.9% across the measured checks. These are separate computer calculations, not timings of the published Lean proof. No part of that proof has been replaced.

## The problem

A forest is a graph with no cycles. An independent set is a set of vertices, no two of them joined by an edge. For a forest $F$, let $i_k$ be the number of independent sets with $k$ vertices, and let $\alpha$ be the size of the largest one.

> For every finite forest and every $k$ with $1 \le k < \lfloor (2\alpha+1)/3 \rfloor$, is it true that $i_k^2 \ge i_{k-1} i_{k+1}$?

In words: over about the first two-thirds of the sequence, is the square of each count at least the product of its two neighbours? This property is called log-concavity.

The question is Problem 6.3 in V. E. Levit, *Barrier Log-Concavity of Large Forests*, [arXiv:2610.22098](https://arxiv.org/abs/2610.22098). Levit writes the cutoff as $\lceil (2\alpha-1)/3 \rceil$, which is the same number.

**Example.** The path on 7 vertices has counts 1, 7, 15, 10, 1, so $\alpha = 4$ and the question covers $k = 1$ and $k = 2$. Both hold: $49 \ge 15$ and $225 \ge 70$.

**Why stop at two-thirds?** From that point on the sequence is already known never to rise (Levit and Mandrescu, [arXiv:math/0406623](https://arxiv.org/abs/math/0406623)), and the inequality itself can fail there. Kadrawi, Levit, Yosef and Mizrachi found two trees on 26 vertices that break it. In one of them $\alpha = 14$ and the failure is at $k = 13$.

## Why it matters

- It is an open question from a recent preprint, with a short, clean statement.
- A yes with strict inequality would also show that $i_k^2 > i_{k-1} i_{k+1}$ whenever $i_{k+1} > i_k$, in every forest. Levit's preprint proves this for all sufficiently large forests.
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

**What we claim.** For every finite forest and every $k$ in the range of the question, $i_k^2 > i_{k-1} i_{k+1}$. The answer to the question would be yes, with strict inequality.

"Claimed" means that we have a complete written argument and a formal version that Lean accepts. All reviews so far are internal and were done by AI systems. They found mistakes in the written explanation along the way, which we repaired, and no counterexample.

**The cases.** Try the first three cases in order. For the remaining forests, split according to the noise. The "noise" of the coins is the average variance of the number of heads.

| Case | How the argument treats it |
|---|---|
| $k = 1$ to $5$ | Direct counting for $k = 1, 2$. For $k = 3, 4, 5$, a computer check of all forests with up to 18 vertices and a counting inequality for larger ones |
| No component has more than two vertices | A lemma on products of log-concave sequences |
| The forest is large compared with $k$ | A counting inequality |
| The noise is at least 40 | The coin method, with one general estimate |
| The noise is below 40 | The coin method, with a table of 225 rows |

The chance that a free vertex is in the random set stays below 0.74 throughout the range of the question.

**Lean.** The Lean 4 project uses Mathlib and states the result with Mathlib's own definitions. The theorem has no extra hypotheses, and it depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`. Every computation is checked by Lean's kernel, and none relies on compiled code (`native_decide`). The [guide in the `lean` folder](lean/README.md) shows the statement, how to run the check yourself, and where each step of the argument is.

**How it was checked.** The current Lean project has 245 modules. We first built the nine-comparison version from scratch, then integrated the cubic identity and rebuilt the affected modules. An independent checker, NanoDa, checked all 70,743 exported theorem bodies in 81 parts, including the Mathlib dependencies. The [Lean guide](lean/README.md#what-we-have-checked) describes how the parts fit together and which checks were repeated for publication.

**What became simpler.** An earlier version had 247 rows in the table for small noise; this one has 225. A separate calculation in the size bound went from 315 boxes to 22 rectangles. The key was noticing that only two of the three variables enter the logarithms. The third can be handled over its entire range by checking the sign of a cubic. The [30 December version](https://github.com/Xeit-AI-Inc/forest-prefix-log-concavity/tree/d5ace3cb9cbe422808704a34113544cda2ff9385/lean) remains available.

**Why nine comparisons suffice.** In the joint bound on width and displacement, we compared two groups separately before combining them. Convexity then gives the bound for every split. The detail that matters is which group must be present: its fixed charge is available even in a comparison where its share tends to zero. This reduced nineteen families of checks to nine per activity band, and 1,271 cells to 924. The number of polynomial checks on those cells fell from 5,063 to 3,675. The zero-mass case still needs its own test.

**The cubic identity.** Instead of subdividing an interval to check the signs of cubic polynomials, we write each cubic as a sum of four terms whose signs are easy to check on the whole interval. The [formal calculation](lean/FPL/Disp/Mixed/Nine.lean) handles the scalar and matrix conditions. The identity replaced 22 side checks and their well-formedness checks, but removed none of the 924 cells. In two paired timings of the nine affected modules, average kernel replay went from 60.33 to 59.88 seconds. The compiled files grew. We see the gain here as a simpler explanation, not a reliable speedup.

**What is missing.**

- A reader outside the project. Nothing replaces this. Lean checks that the formal proof is correct. A person still has to judge whether the formal statement says what it should, and whether the written argument is clear and sound.
- A run of the checks on a second computer. So far they have all run on one. With the Lean files posted, anyone can do this.
- A posted written proof. The working draft now gives the nine-comparison argument in Lemma 5.M and the cubic identity in Appendix B.1. The manuscript is not part of this release.

**Computer checks of the statement itself.** We found no counterexample among all trees with up to 23 vertices, all forests with up to 20 vertices, and 6,189 test trees with up to 2,500 vertices. Earlier published computations already cover all trees with up to 25 vertices. This is evidence, not proof.

**Overlap with Levit's work.** His preprint contains a proof of the inequality when the forest has at least $2k^2 - 4$ vertices, and it cites a companion preprint, which we have not seen, for the first twelve inequalities.

## Credit

- **The problem** is due to Vadim E. Levit.
- **The method** builds on work on a related question: whether these sequences always rise and then fall. T. Zhang and W. Li announced a proof ([doi:10.5281/zenodo.22999166](https://doi.org/10.5281/zenodo.22999166)), and W. Li, K. Vallier and T. Zhang a second one ([arXiv:2610.07943](https://arxiv.org/abs/2610.07943)). The coin-flip reduction, the choice of the fixed independent set and the idea of bounding these three quantities are due to Zhang and Li. The second paper develops them further. We also use specific steps from it (a variance identity, a product bound for the free vertices, a way of grouping a vertex's children, and the induction behind the width bound), and from the first paper the way the coin-flip kernel is bounded from below. We adapt all of this to a different inequality, and we claim no priority over these authors for any of the method's techniques.
- **Counting the ways to extend an independent set**, and tuning the random set so that its average size is $k$, are both used by E. X. Fang, J. Lu, E. Nevo, Y. Yao and H. Zheng ([arXiv:2609.20961](https://arxiv.org/abs/2609.20961)). Levit's preprint also uses the counting method.
- **No theorem from these papers is assumed.** Whatever the proof needs from them is proved again.

The authors named above have not reviewed or endorsed this work. Any errors are ours.

This is a Xeit AI project. The research is carried out largely by AI agents under human direction.

## Licence

You may use, share and adapt this work, including commercially, as long as you give credit. It is licensed under [Creative Commons Attribution 4.0](LICENSE). Suggested credit: "Forest prefix log-concavity, Xeit AI, https://github.com/Xeit-AI-Inc/forest-prefix-log-concavity".
