import FPL.Sparse.Counts
import FPL.Sparse.Gaps
import FPL.Sparse.Small
import FPL.Coins.Graph

/-!
# 4: many vertices, small ranks, small components

The statements 4.1, 4.2, 4.3 and 4.5.  `Rk k n s` is `𝓡_k(n,s)` and `n0 k` is `n₀(k)`, the least integer `n ≥ 3k`
with `𝓡_k(n,·) > 0` on `[0, 2k-2]` (`FPL/Setting.lean`); `compSize G v` is the number of vertices of the component of
`v`.  4.4 is `FPL.Sparse.rank_le_five_strict` in `FPL/Sparse/Census/Forests.lean`.

S is claimed, not established.
-/

open Finset
open scoped Classical

namespace FPL.Sparse

variable {V : Type} [Fintype V]

/-- **[4.1] Slab inequality.** For a forest, `k ≥ 3`, `i_{k-1}, i_k > 0`, with `x = k i_k / i_{k-1}` and
`σ = x - (n - 3k + 3)`: `0 ≤ σ ≤ 2k-2`, and
`x((k-2)(n+3) - (k+2)σ + 2k²/n) - k²σ(2k-2-σ) ≤ (k-2) M` where
`M = k²(k+1)(i_k² - i_{k-1} i_{k+1}) / i_{k-1}²`. -/
theorem slab_inequality (G : SimpleGraph V) (hG : G.IsAcyclic) (k : ℕ) (hk : 3 ≤ k)
    (h1 : 0 < cnt G (k - 1)) (h2 : 0 < cnt G k) (n x σ M : ℝ) (hn : n = Fintype.card V)
    (hx : x = k * cnt G k / cnt G (k - 1)) (hσ : σ = x - (n - 3 * k + 3))
    (hM : M = (k : ℝ) ^ 2 * (k + 1) * ((cnt G k : ℝ) ^ 2 - cnt G (k - 1) * cnt G (k + 1)) /
      (cnt G (k - 1) : ℝ) ^ 2) :
    0 ≤ σ ∧ σ ≤ 2 * k - 2 ∧
      x * ((k - 2) * (n + 3) - (k + 2) * σ + 2 * (k : ℝ) ^ 2 / n) - (k : ℝ) ^ 2 * σ * (2 * k - 2 - σ) ≤
        (k - 2) * M :=
  s4_1 G hG k hk h1 h2 n x σ M hn hx hσ hM

/-- **[4.2](a) Many vertices.** In a forest with `n ≥ n₀(k)` vertices, `k ≥ 3` and `i_k > 0`:
`i_k² > i_{k-1} i_{k+1}`. -/
theorem logConcave_of_many_vertices (G : SimpleGraph V) (hG : G.IsAcyclic) (k : ℕ) (hk : 3 ≤ k)
    (hn : n0 k ≤ Fintype.card V) (h : 0 < cnt G k) : cnt G (k - 1) * cnt G (k + 1) < cnt G k ^ 2 :=
  s4_2a G hG k hk hn h

/-- **[4.2](b) The values of `n₀`.** `n₀(k) = 16, 15, 19, 24, 29, 35, 40, 47, 53, 60, 66` for `k = 3, …, 13`, so
`n₀(k) ≤ 5k+1` there.  (A hand proof: no computation is run.) -/
theorem n0_values :
    (n0 3 = 16 ∧ n0 4 = 15 ∧ n0 5 = 19 ∧ n0 6 = 24 ∧ n0 7 = 29 ∧ n0 8 = 35 ∧ n0 9 = 40 ∧ n0 10 = 47 ∧
      n0 11 = 53 ∧ n0 12 = 60 ∧ n0 13 = 66) ∧ ∀ k : ℕ, 3 ≤ k → k ≤ 13 → n0 k ≤ 5 * k + 1 := by
  obtain ⟨a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, -⟩ := C2
  exact ⟨⟨a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩, s4_2b⟩

/-- **[4.2](c)** `n₀(k) - 1 < k^{3/2} + (3/2)k + k^{1/2}` for `k ≥ 4`. -/
theorem n0_lt (k : ℕ) (hk : 4 ≤ k) :
    (n0 k : ℝ) - 1 < k * Real.sqrt k + 3 / 2 * k + Real.sqrt k :=
  s4_2c k hk

/-- **[4.3] Few vertices make the activity large.** If `3 ≤ k < α`, `E|S| = k` at activity `l` and
`n ≤ n₀(k) - 1`, then `q ≥ k/(n₀(k) - 1)`; and if `k ≥ 4` then `q > 1/(√k + 3/2 + 1/√k)`. -/
theorem dense_of_few_vertices (G : SimpleGraph V) (k : ℕ) (hk : 3 ≤ k) (h : k < alpha G) {l : ℝ} (hl : 0 < l)
    (hm : meanS G l = k) (hn : Fintype.card V ≤ n0 k - 1) :
    (k : ℝ) / ((n0 k : ℝ) - 1) ≤ qq l ∧ (4 ≤ k → 1 / (Real.sqrt k + 3 / 2 + 1 / Real.sqrt k) < qq l) :=
  s4_3 G k hk h hl hm hn

/-- **[4.5] Small components.** In a forest all of whose components have at most two vertices,
`i_k² > i_{k-1} i_{k+1}` for `0 < k < α`. -/
theorem logConcave_of_small_components (G : SimpleGraph V) (hG : G.IsAcyclic) (h : ∀ v, compSize G v ≤ 2)
    (k : ℕ) (hk : 0 < k) (hk' : k < alpha G) : cnt G (k - 1) * cnt G (k + 1) < cnt G k ^ 2 :=
  s4_5 G hG h k hk hk'

/-- `N₃ = 0` says that every component has at most two vertices. -/
theorem N3_eq_zero_iff (G : SimpleGraph V) : N3 G = 0 ↔ ∀ v, compSize G v ≤ 2 :=
  Coins.s5_N3 G

end FPL.Sparse

#print axioms FPL.Sparse.slab_inequality
#print axioms FPL.Sparse.logConcave_of_many_vertices
#print axioms FPL.Sparse.n0_values
#print axioms FPL.Sparse.n0_lt
#print axioms FPL.Sparse.dense_of_few_vertices
#print axioms FPL.Sparse.logConcave_of_small_components
#print axioms FPL.Sparse.N3_eq_zero_iff
