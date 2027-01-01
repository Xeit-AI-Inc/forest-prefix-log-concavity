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
