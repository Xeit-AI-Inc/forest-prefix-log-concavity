# The Lean proof

A Lean 4 formalisation of a proof that the independence sequence of every finite forest is strictly log-concave below rank $\lfloor(2\alpha+1)/3\rfloor$.

**The theorem is claimed, not established.** Lean's kernel accepts this proof. No outside mathematical verdict is on record.

**31 December 2026: cubic edition.** The statement in [Strict.lean](FPL/Strict.lean) is unchanged from [30 December](https://github.com/Xeit-AI-Inc/forest-prefix-log-concavity/tree/d5ace3cb9cbe422808704a34113544cda2ff9385/lean). The proof now compares the two incoming groups before averaging. This reduces the joint estimate to nine families of comparisons per band. A cubic identity proves the separate sign conditions.

## The theorem

In [`FPL/Strict.lean`](FPL/Strict.lean), stated only with Mathlib's own definitions:

```lean
theorem FPL.Bridge.theoremS_strict_ncard {V : Type u} [Finite V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) (k : ℕ) (h1 : 1 ≤ k)
    (h2 : k < (2 * G.indepNum + 1) / 3) :
    (G.indepSetSet (k - 1)).ncard * (G.indepSetSet (k + 1)).ncard < (G.indepSetSet k).ncard ^ 2
```

`G.IsAcyclic` says that `G` is a forest. `G.indepNum` is α, the size of a largest independent set. `(G.indepSetSet k).ncard` is the number of independent sets with exactly `k` vertices. The division is division of natural numbers, which rounds down.

To judge the claim you need to trust Lean's kernel and read this one statement. There are no other hypotheses.

## Check it yourself

You need [elan](https://github.com/leanprover/elan), Lean's version manager. It installs the right Lean version by itself.

```sh
git clone https://github.com/Xeit-AI-Inc/forest-prefix-log-concavity
cd forest-prefix-log-concavity/lean
lake exe cache get
lake build
```

`lake exe cache get` downloads a compiled Mathlib. `lake build` builds the 245 project modules. Use the checked-in Lean `v4.35.0-rc2` and Mathlib revision `065356127b1dc0016f66b7283ce0ce2c4055aa55`. The 74-minute timing for the preceding release is not a timing for this one.

At the end of `FPL/Strict.lean` Lean prints the axioms the theorem depends on:

```
'FPL.Bridge.theoremS_strict_ncard' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are Lean's three standard axioms. There is no `sorry`, no added axiom and no `native_decide`: every computation is evaluated by the kernel. [`FPL/Audit.lean`](FPL/Audit.lean) checks this for every declaration in the project, and the build fails if anything else turns up.

## What we have checked

- **Compilation.** We built the nine-comparison proof from an empty project cache. The cubic change affected three sources; eleven modules were rebuilt. All 245 compiled modules were checked against their source and dependency hashes. The public copy retains the comment edits from the previous release.
- **A second checker.** NanoDa accepted 70,743 theorem bodies in 81 parts for the cubic version. Each part assumes the statements of bodies outside it, and checks its own interval. The intervals together cover the dependency-ordered export exactly once, without gaps or overlaps. This uses the partition and coverage check as well as the checker. It was not one monolithic run.
- **Scope.** The export roots were `FPL.theoremS` and `FPL.Bridge.theoremS_strict_ncard`. The 70,773-body control run and the 77,368-body December 30 run are different exports. The project audit separately checks the axioms of the imported declarations.
- **Publication check.** We recompiled `FPL.Strict` and `FPL.Audit` against the verified compiled dependencies. The audit found only the three standard axioms among 30,621 declarations in the 244 imported modules. The fresh export of the two roots matched the NanoDa-checked stream byte for byte (SHA-256 `6d67f0860812a936d1da68ba2f0323acbad3828dcbad04b9119bb11ecaf844a7`). This was an incremental check, not another clean build or a second NanoDa run.

All of this ran on one computer. A run by somebody else would be welcome.

## Following the joint estimate

1. [JointInputs.lean](FPL/Disp/Mixed/JointInputs.lean) supplies the convexity argument and the root comparison. A group that must be present contributes its fixed fee even as its share tends to zero. A vertex with no incoming mass needs a separate test.
2. [Nine.lean](FPL/Disp/Mixed/Nine.lean) gives `mixed_of_nine`. The same file proves `printed_side_signs` and transfers the result with `eleven_of_printed`. On the upper band the interpolation is of a quadratic form at a fixed vector, not of its determinant.
3. [Low.lean](FPL/Disp/Mixed/Low.lean) and [Window.lean](FPL/Disp/Mixed/Window.lean) apply these facts on the closed intervals [1.21, 1.61] and [1.61, 2.51]. Both include the join. There are 130 and 794 cells respectively. Across the two bands, 901 interior and 16 tail cells require four polynomial checks apiece; seven zero-mass cells require one each. The 3,675 checks remain after the sign simplification.

The earlier `FPL.Disp.mixed_of_cond` and `FPL.Disp.Mixed.prices_ok` still compile and appear in the historical list in `Audit.lean`. Neither is a dependency of the strict theorem in this edition.

## Where things are

The numbers are those of the statements in the written proof. That proof is not posted here yet.

| No. | What it says | Lean name |
|---|---|---|
| 1.1 | the theorem | `FPL.Bridge.theoremS_strict_ncard`; with the project's definitions `FPL.theoremS_strict` |
| 1.B | strict log-concavity wherever the sequence rises | `FPL.Bridge.barrier_strict_ncard` |
| 2.1, 2.2 | the free vertices are independent coins; how the variances split | `FPL.coins_law`, `FPL.variance_split` |
| 2.3 | the criterion: a positive mean second difference gives the inequality | `FPL.logConcave_of_mean_kernel_pos` |
| 3.2 | the activity at which the mean size is `k` | `FPL.HardCore.exists_activity_mean` |
| 3.3 | the variance as a sum over the vertices | `FPL.HardCore.cov_eq_sum_innovations` |
| 3.4, 3.5 | the heaviest independent set and its weight as a sum over the vertices | `FPL.HardCore.exists_heaviest`, `FPL.HardCore.heaviest_eq_sum_excess` |
| 3.6, 3.7 | potentials on a rooted forest | `FPL.telescope`, `FPL.HardCore.two_state` |
| 4.1, 4.2 | forests with many vertices | `FPL.Sparse.slab_inequality`, `FPL.Sparse.logConcave_of_many_vertices` |
| 4.A | products of log-concave sequences | `FPL.product_lemma` |
| 4.4 | ranks 1 to 5, with the census of trees up to 18 vertices | `FPL.Sparse.rank_le_five_strict` |
| 4.5 | components with at most two vertices | `FPL.Sparse.logConcave_of_small_components` |
| 5.L, 5.1, 5.M | the displacement theorem and its two special forms | `FPL.Disp.var_le`, `FPL.Disp.var_two_le`, `FPL.Disp.Mixed.mixed_of_nine` |
| 5.2, 5.6 | the bounds on displacement and width | `FPL.Disp.theta_le_low`, `FPL.Disp.theta_omega`, `FPL.Disp.mixed_line` |
| 5.3 | width at low activity | `FPL.Width.var_free_le_mean_free` |
| 5.4, 5.5 | few coins are exponentially unlikely | `FPL.Vac.vacancy_exp`, `FPL.Vac.vacancy_closed` |
| 5.7, 5.8 | the size bound | `FPL.Size.mean_ge_of_potential`, `FPL.Size.size_formula` |
| 6.1, 6.2, 6.3 | the coin step | `FPL.Coin.K_identity`, `FPL.Coin.pointwise`, `FPL.Coin.coin_step` |
| 7.1, 7.4 | the certificates for small variance | `FPL.Rows.row_lemma`, `FPL.Rows.High.low_rows_at`, `FPL.Rows.High.sep_rows_at`, `FPL.Rows.High.joint_rows_at` |
| 8.C, 8.2 | the last case, and the end of the proof | `FPL.Sit.unified`, `FPL.theoremS_strict` |

| Folder | Contents |
|---|---|
| `FPL/Coins`, `FPL/HardCore` | sections 2 and 3: coins, and the hard-core measure on a forest |
| `FPL/Sparse` | section 4: counting, the product lemma, the census |
| `FPL/Disp`, `FPL/Width`, `FPL/Vac`, `FPL/Size` | section 5: displacement, width, vacancy, size |
| `FPL/Coin` | section 6: the coin step |
| `FPL/Rows` | section 7: the table of 225 rows and its checker |
| `FPL/Proof.lean`, `FPL/Bridge.lean`, `FPL/Strict.lean` | section 8, and the translation into Mathlib's words |

Some file names and comments still use an earlier numbering: `Case4` and `Case5` hold parts of section 8, and "5.5(a)" is a weaker vacancy bound.

Files under `Cert`, `FPL/Size/Ray*.lean` and `FPL/Rows/High` hold the finite computations. The data in them (polynomials, rows) were found by numerical search. Nothing about the search enters the proof: the kernel checks that the data do what is needed.

Methods and ideas taken from other authors are credited in the [main README](../README.md#credit). Licence: [CC BY 4.0](../LICENSE).
