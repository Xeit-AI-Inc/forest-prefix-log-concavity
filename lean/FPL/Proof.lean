import FPL.Rows.High.Unified
import FPL.Sparse.Census.Forests

/-!
# 8.2: the proof of Theorem S, by the case list

`FPL.theoremS_strict`, strict at every rank and with no hypothesis.  What this file shows is that Lean's kernel accepts a
derivation of the statement in this project; nobody outside this work has read the statement, the text or the project.

The case list, in its order: `k ≤ 5` (4.4); no component with three vertices (4.5); `n ≥ n₀(k)` (4.2(a));
otherwise use 5.8 and 8.C (coin from V = 40, one row below).

S is claimed, not established.
-/

open Finset
open scoped Classical
namespace FPL
variable {V : Type} [Fintype V] {G : SimpleGraph V} {k : ℕ} {l : ℝ} {A : Finset V}

/-- **[5.6(b)] The mixed bound (M) in one line.**  For every forest with a vertex, every heaviest set `A` and every
activity `121/100 ≤ l ≤ 251/100`:  `θ + (7/50) ω - R/4 ≤ 557/1000 + (l - 9/5)²/4`. -/
theorem Disp.mixed_line {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.IsAcyclic) (hn : 0 < Fintype.card V)
    {l : ℝ} (h0 : 121 / 100 ≤ l) (h1 : l ≤ 251 / 100) (A : Finset V) (hA : Heaviest G l A) :
    theta G l A + 7 / 50 * omega G l A - 1 / 4 * RR G l A ≤ 557 / 1000 + (l - 9 / 5) ^ 2 / 4 :=
  Disp.Mixed.mixed_line G hG hn h0 h1 A hA

/-- **[8.2]** Statement 1.1 with the definitions of the project: for every finite forest and every `1 ≤ k < ⌊(2α+1)/3⌋`,
`i_{k-1} i_{k+1} < i_k²`.  (S is claimed, not established.) -/
theorem theoremS_strict (V : Type) [Fintype V] (G : SimpleGraph V) (hG : G.IsAcyclic) (k : ℕ) (hk : 1 ≤ k)
    (hcut : k < cutoff G) : cnt G (k - 1) * cnt G (k + 1) < cnt G k ^ 2 := by
  obtain ⟨-, -, hα, -, hck, -⟩ := rank_below_cutoff G k hk hcut
  -- Case 1: `k ≤ 5` (4.4)
  by_cases h5 : k ≤ 5
  · exact Sparse.rank_le_five_strict G hG k hk h5 hcut
  -- Case 2: no component with three vertices (4.5)
  by_cases hN : N3 G = 0
  · exact Sparse.logConcave_of_small_components G hG ((Sparse.N3_eq_zero_iff G).mp hN) k (by omega) (by omega)
  -- Case 3: `n ≥ n₀(k)` (4.2a)
  by_cases hn : n0 k ≤ Fintype.card V
  · exact Sparse.logConcave_of_many_vertices G hG k (by omega) hn hck
  -- a situation: `λ = λ_k` and a heaviest set
  obtain ⟨l, ⟨hl, hm⟩, -⟩ := HardCore.exists_activity_mean G k (by omega) (by omega)
  obtain ⟨A, hA⟩ := HardCore.exists_heaviest G l
  have S : Sit G k l A :=
    { ac := hG, cut := hcut, k6 := by omega, l0 := hl, mean := hm, hv := hA, n3 := by omega, nlt := by omega }
  -- Last case: 5.8 and the variance split.
  have hlt : l < 84 / 31 := (Size.size_formula G hG k hk hcut hl hm A hA).1
  exact S.unified (by linarith)

/-- The weaker form `FPL.TheoremS`: `≤`, and `<` from rank 6 on. -/
theorem theoremS : TheoremS :=
  fun V _ G hG k hk hc => have h := theoremS_strict V G hG k hk hc; ⟨h.le, fun _ => h⟩

end FPL

/-- The weaker form (`FPL.theoremS`) with every name written out. -/
example : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.IsAcyclic → ∀ k : ℕ, 1 ≤ k → k < FPL.cutoff G →
    FPL.cnt G (k - 1) * FPL.cnt G (k + 1) ≤ FPL.cnt G k ^ 2 ∧
      (6 ≤ k → FPL.cnt G (k - 1) * FPL.cnt G (k + 1) < FPL.cnt G k ^ 2) :=
  FPL.theoremS

#print axioms FPL.Disp.mixed_line
#print axioms FPL.theoremS
#print axioms FPL.theoremS_strict
