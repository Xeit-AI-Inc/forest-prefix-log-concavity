import FPL.Coins.Basic
import FPL.Coin.Kernel
import FPL.HardCore.Core.Toggle
import FPL.Coins.Variance
import FPL.Sparse.Gaps

/-!
# 2.2 and 2.3: the two statements on the coins

2.2 (`FPL.variance_split`) and 2.3 (`FPL.logConcave_of_mean_kernel_pos`): `E K_τ(m,d) > 0` at an activity gives
strict log-concavity at the rank `k`.  Both rest on 2.1 through the rule for means.

Notation (`FPL/Setting.lean`): `hc G l` the hard-core law at activity `l`, `ex`, `var`, `cov` mean, variance and
covariance of a finite law, `qq l = l/(1+l)`, `mA G A T` the number `m` of vertices of `A` with no neighbour in `T`,
`dA A k T = k - |T \ A|`, `eA = d - q m`, `XA = E m`, `VA = q(1-q) X`, `wt = W(A)`, `szS = |S|`, `nA = N_A`.

S is claimed, not established.
-/

open FPL.HardCore
open Finset
open scoped Classical

namespace FPL

variable {V : Type} [Fintype V]

/-- **[2.2] Variances split.** `W(A) = qX`; `Var|S| = V + Var e`; `Var N_A = V + q² Var m`;
`Cov(N_A,|S|) = V - q Cov(m,e)`; and if `E|S| = k` then `E e = 0`. -/
theorem variance_split (G : SimpleGraph V) {l : ℝ} (hl : 0 < l) (A : Finset V) (hA : IsInd G A) (k : ℤ) :
    wt G l A = qq l * XA G l A ∧
    var (hc G l) szS = VA G l A + var (hc G l) (eA G l A k) ∧
    var (hc G l) (nA A) = VA G l A + qq l ^ 2 * var (hc G l) (fun T => (mA G A T : ℝ)) ∧
    cov (hc G l) (nA A) szS = VA G l A - qq l * cov (hc G l) (fun T => (mA G A T : ℝ)) (eA G l A k) ∧
    (meanS G l = k → ex (hc G l) (eA G l A k) = 0) :=
  ⟨Coins.s3_1b G hl A hA, (Coins.s3_1c G hl A hA k).1, (Coins.s3_1c G hl A hA k).2.1, (Coins.s3_1c G hl A hA k).2.2,
    Coins.s3_1d G hl A hA k⟩

/-- **[2.3], the identity behind it.** `E K(m,d) = 2P_k - P_{k-1} - P_{k+1}` for every integer `k`, with
`P_j = P(|S| = j)`. -/
theorem mean_kernel_eq (G : SimpleGraph V) {l : ℝ} (hl : 0 < l) (A : Finset V) (hA : IsInd G A) (k : ℤ) :
    ex (hc G l) (fun T => Coin.K (qq l) (mA G A T) (dA A k T)) =
      2 * Sparse.PP G l k - Sparse.PP G l (k - 1) - Sparse.PP G l (k + 1) := by
  have hK : ∀ (q : ℝ) (m : ℕ) (d : ℤ), Coin.K q m d = Kt 1 q m d := fun q m d => by
    have h : ∀ j, Coin.bin q m j = bin q m j := fun _ => rfl
    simp only [Coin.K, Kt, h, inv_one, one_mul]
  simpa only [hK, inv_one, one_mul] using Sparse.s3_1e_int G hl A hA k 1

/-- `P(|S| = j) = i_j λ^j / Z`. -/
theorem prob_card_eq (G : SimpleGraph V) {l : ℝ} (j : ℕ) : Sparse.PP G l j = cnt G j * l ^ j / Z G l := by
  have h : ∀ T : Finset V, hc G l T * (if (T.card : ℤ) = j then 1 else 0)
      = if IsInd G T ∧ T.card = j then l ^ j / Z G l else 0 := by
    intro T
    unfold hc
    by_cases h1 : IsInd G T <;> by_cases h2 : T.card = j <;> simp [h1, h2]
  rw [Sparse.PP, ex, sum_congr rfl fun T _ => h T, sum_ite, sum_const_zero, add_zero, sum_const,
    nsmul_eq_mul, cnt, mul_div_assoc]

/-- **[2.3] Criterion.** If `k ≥ 1` and `E K(m,d) > 0` for some activity `l > 0` and some independent set `A`, then
`i_k² > i_{k-1} i_{k+1}`. -/
theorem logConcave_of_mean_kernel_pos (G : SimpleGraph V) {l : ℝ} (hl : 0 < l) (A : Finset V) (hA : IsInd G A)
    (k : ℕ) (hk : 1 ≤ k)
    (h : 0 < ex (hc G l) (fun T => Coin.K (qq l) (mA G A T) (dA A k T))) :
    cnt G (k - 1) * cnt G (k + 1) < cnt G k ^ 2 := by
  have e1 : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
  have e2 : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by omega
  rw [mean_kernel_eq G hl A hA k, e1, e2, prob_card_eq, prob_card_eq, prob_card_eq] at h
  have hZ := Core.Z_pos G hl
  have key : (cnt G (k - 1) : ℝ) * l ^ (k - 1) + (cnt G (k + 1) : ℝ) * l ^ (k + 1)
      < 2 * ((cnt G k : ℝ) * l ^ k) := by
    have := mul_pos h hZ
    have e : (2 * ((cnt G k : ℝ) * l ^ k / Z G l) - (cnt G (k - 1) : ℝ) * l ^ (k - 1) / Z G l
          - (cnt G (k + 1) : ℝ) * l ^ (k + 1) / Z G l) * Z G l
        = 2 * ((cnt G k : ℝ) * l ^ k) - (cnt G (k - 1) : ℝ) * l ^ (k - 1)
          - (cnt G (k + 1) : ℝ) * l ^ (k + 1) := by
      field_simp
    rw [e] at this
    linarith
  exact_mod_cast sq_gt_of_tilted (a := (cnt G (k - 1) : ℝ)) (b := (cnt G k : ℝ)) (c := (cnt G (k + 1) : ℝ))
    (τ := 1) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hl one_pos k hk (by simpa only [inv_one, one_mul] using key)

end FPL

#print axioms FPL.coins_law
#print axioms FPL.variance_split
#print axioms FPL.logConcave_of_mean_kernel_pos
#print axioms FPL.mean_kernel_eq
