# The Lean proof

A Lean 4 formalisation of a proof that the independence sequence of every finite forest is strictly log-concave below rank $\lfloor(2\alpha+1)/3\rfloor$.

**The theorem is claimed, not established.** Lean's kernel accepts this proof. No mathematician outside the project has yet reviewed the statement, the written argument or these files.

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

`lake exe cache get` downloads a compiled Mathlib. `lake build` then compiles the 252 files here. On our computer (12 cores, 32 GB of memory) that took 74 minutes with six threads, while other work was running. The build prints some style warnings and no errors.

At the end of `FPL/Strict.lean` Lean prints the axioms the theorem depends on:

```
'FPL.Bridge.theoremS_strict_ncard' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are Lean's three standard axioms. There is no `sorry`, no added axiom and no `native_decide`: every computation is evaluated by the kernel. [`FPL/Audit.lean`](FPL/Audit.lean) checks this for every declaration in the project, and the build fails if anything else turns up.

## What we have checked

- **Two builds from an empty folder**, one of them from the files posted here with `lake build`. For that one we used a local copy of Mathlib instead of the download. Both succeeded, and the exported proofs are the same, byte for byte.
- **A second checker.** The program nanoda, a checker for Lean proofs written independently of Lean, accepted the whole proof with everything it uses from Mathlib: 77,368 theorems. This was done in 192 parts. Each theorem was checked in exactly one part, and the other parts took it as given.
- **An audit inside the project**, `FPL/Audit.lean`, as described above.

All of this ran on one computer. A run by somebody else would be welcome.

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
| 5.L, 5.1, 5.M | the displacement theorem and its two special forms | `FPL.Disp.var_le`, `FPL.Disp.var_two_le`, `FPL.Disp.mixed_of_cond` |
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
