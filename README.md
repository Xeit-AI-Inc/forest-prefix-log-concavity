# Forest prefix log-concavity

**Status, 22 December 2026: open.** We are trying to prove it. This page summarises what we have done and where the work stands.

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

The plan is to bound these three for every forest and, separately, to prove a statement about coin flips that says how much of each is allowed. So far we claim both only for the middle range in the table below.

## Where it stands

"Claimed" means that we have a written argument, checked by AI agents only. No person has checked it, and the full argument has not been checked in a proof assistant. The proofs are not posted here yet.

Every coin has the same bias: the chance that a free vertex is in the random set. For a given forest, the bias rises with $k$. Shares are of all the ranks in question, over all trees with 4 to 20 vertices.

| Part of the problem | Share | Status |
|---|---|---|
| Coin bias below 1/5 | 38% | Open, except the cases below |
| Coin bias 1/5 to 0.62, every forest | 61% | Claimed |
| Coin bias above 0.62 | 1.3% | Open, and probably the hardest part |

The shares flatter the first row. In trees this small, every rank with bias below 1/5 is one of $k = 1$ to $4$, which are covered by the cases below. Larger forests have many more ranks there, and most of the work left at that end is in them.

Within the range of the question, two further sets of cases are also claimed: $k \le 4$ for every forest, and $k \ge 4$ when the forest has at least $3k\sqrt{k} + 6k$ vertices. These overlap with Levit's work. His preprint proves the inequality when the forest has at least $2k^2 - 4$ vertices, and it cites a companion preprint, which we have not seen, for the first twelve inequalities.

**Computer checks.** We found no counterexample among all trees with up to 23 vertices, all forests with up to 20 vertices, and 6,189 test trees with up to 2,500 vertices. Earlier published computations already cover all trees with up to 25 vertices. This is evidence, not proof.

## Credit

- **The problem** is due to Vadim E. Levit.
- **The method** builds on work on a related question: whether these sequences always rise and then fall. T. Zhang and W. Li announced a proof ([doi:10.5281/zenodo.22999166](https://doi.org/10.5281/zenodo.22999166)), and W. Li, K. Vallier and T. Zhang a second one ([arXiv:2610.07943](https://arxiv.org/abs/2610.07943)). The coin-flip reduction, the choice of the fixed independent set and the idea of bounding these three quantities are due to Zhang and Li. The second paper develops them further. We are adapting them to a different inequality.

The authors named above have not reviewed or endorsed this work. Any errors are ours.

This is a Xeit AI project. The research is carried out largely by AI agents under human direction.

## Licence

You may use, share and adapt this work, including commercially, as long as you give credit. It is licensed under [Creative Commons Attribution 4.0](LICENSE). Suggested credit: "Forest prefix log-concavity, Xeit AI, https://github.com/Xeit-AI-Inc/forest-prefix-log-concavity".
