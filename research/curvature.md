# Why count two more coin flips?

Research note, 1 January 2027. This is a proposed simplification of the application in the last case, not a new release of [the proof](../lean/README.md).

## The problem in one picture

Tilt the independent sets by a factor $\lambda$ per occupied vertex so that the mean size is $k$. Expose the configuration outside a maximum-weight independent set. If $m$ vertices remain free, their occupations are independent coins with success probability $q=\lambda/(1+\lambda)$. We need $d$ more successes to reach $k$.

Let $b_m(d)$ be their binomial probability, zero at impossible counts. Write

$$K=2b_m(d)-b_m(d-1)-b_m(d+1).$$

We want a positive **average**, not positivity in every configuration. For example, take eleven disjoint paths of three vertices at $\lambda=2$, marking their leaves. The mean is 14. With nine centres occupied we need five heads from four coins. Then $K=-q^4$. Throwing out that impossible central count would discard a real loss.

The average is twice the probability of size $k$ minus the two neighbouring probabilities. If positive, the middle probability beats their arithmetic mean, hence their geometric mean. The factors from the tilt cancel in the comparison of the three counts.

## The common calculation

Put $n=m+2$, $j=d+1$, $\kappa=q(1-q)$ and $e=d-mq$. Express the three masses with a common binomial factor:

$$n(n-1)\kappa^2 K=b_n(j)\,[n\kappa-e(e+1-2q)].$$

The bracket tells us where curvature changes sign. Adding a term linear in $e$ or in $m-\mathbb E m$ does not change the average. That lets us compensate for the negative configurations using bounds on displacement, variation in the number of free vertices, and the probability of leaving very few vertices free. The coefficients must be chosen for the law, not separately for each outcome.

For $V=\kappa\mathbb E m$ at least 8 the proposed argument uses a common score. At $V\ge40$ it bounds the mass in the direction dictated by the sign of the bracket. For $8\le V\le40$, Pascal's recurrence carries a finite strip of checks to all larger rows. Below 8 several fitted choices are still needed. Existing bounds on the forest remain essential.

## Evidence and limits

The six-cycle study checked six auxiliary statements separately in Lean: finite separation with a five-point test, a low-bias exclusion under marginal hypotheses, a Pascal identity, two conditional transfer results, and a payment estimate under signed logarithmic bounds. They do not verify the finite scans or combine into a second formal proof. The original scan used integer enclosures on a computer; its replays initially used the same code.

If the enclosures, domain coverage and hand arguments are correct, the application would not need the existing 225 rows. That is a claim about dependencies in this one application, not about the cost of checking the new argument or about the validity of those rows on larger domains. The December Lean proof is unchanged.

## How far must we check?

A second calculation on 1 January reconstructed the finite checks from the formulas. At medium variance the proof no longer needs to start Pascal's recurrence at the same variance scale for every forest. It only has to go a little past the average number of free coins.

Write $t=1-q$, $X=\mathbb E m$, $V=\kappa X$, $Y=V+2\kappa$, $g=3/8+(4+9q^2)/Y$ and $R=1+q+0.9q^2$. For a fixed law use fixed coefficients $L=\sqrt{2\pi\exp(1)}\,Y^{5/2}$ and $D$ (the moment budget). Let $Q$ be the bracket in the identity above. The score is

$$H_m(d)=LK-Q+Y-D+g(\kappa m-V)^2+\frac{\exp(RV)t^m-1}{8}.$$

Why this score? We have $\mathbb E e=0$, hence $\mathbb E Q=Y-\mathbb E e^2$. Take $D$ to bound $\mathbb E[e^2+g(\kappa m-V)^2]$ from above, and assume $\mathbb E t^m\le\exp(-RV)$. Then $\mathbb E H\le L\mathbb E K$. A positive floor on $H$ is enough.

The three comparisons $H_{m+1}(d), H_m(d), H_m(d-1)$ are related by Pascal's recurrence. The conditional curvature cancels out of their difference. With $U=\kappa m-V$,

$$\frac{H_{m+1}(d)-tH_m(d)-qH_m(d-1)}{\kappa}
=g(2U+\kappa)-2-\frac{\exp(RV)t^m}{8t}.$$

The right side does not depend on the head count. Once it is nonnegative, **an entire new row comes for free**. For $8\le V\le40$ and $U\ge9/4$, we have $Y\le81/2$ and $g\ge3/8+8/81$. Also $\kappa(m-1)\ge V$ and $tR\le1$, so $\exp(RV)t^{m-1}\le1$. The displayed difference is at least $1/144$.

Thus we can check through $\lceil (V+9/4)/\kappa\rceil$ instead of $\lceil48/\kappa\rceil$, including the last seed row. For example, at $q=1/3$ and $V=8$ that means row 47 instead of 216. A separate Lean lemma checks the implication from the finite strip to the full lattice and the average under its stated moment hypotheses. **It assumes the seed inequalities.** It is not integrated into the released Lean proof.

| Same checker, different cutoff | Fixed | Moving |
|---|---:|---:|
| Medium interval tests, including failed parents | 3,433,417 | 2,034,271 |
| Compressed medium certificate, bytes | 472,736 | 337,520 |
| Generate the medium certificate | 14.964 s | 13.084 s |
| Independently read and check it | 8.696 s | 8.508 s |
| Both steps plus the six small checks | 30.539 s | 28.441 s |
| Highest observed generator memory | 144.6 MiB | 192.5 MiB |

These are median wall times from three repetitions on one machine, with each total taken before computing its median. The 40.8% reduction in tests translates into a 6.9% saving across the measured tasks. The separate reader checked all closed subintervals at higher precision. Six small-region checks also passed using a different method: bound the error of interpolation between the end biases while holding the prices at the point being tested fixed. These are computer-assisted checks, not Lean certificates. Nothing here times the released proof against an integrated replacement.
