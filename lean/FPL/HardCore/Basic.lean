import FPL.HardCore.Innovations
import FPL.HardCore.Rooting
import FPL.Coins.Mean
import FPL.Coins.Graph
import FPL.HardCore.Law
import FPL.HardCore.Core.Excess

/-!
# 3: the hard-core measure on a forest

The statements 3.1 to 3.5 in one place.  Notation (`FPL/HardCore/Core/Defs.lean`): a `Rooting G` is a parent map `par`
with a rank that increases away from the roots; `R.ch v` the children of `v`, `R.below v` the vertex `v` with its
descendants, `R.rho`, `R.r = ρ/(1+ρ)`, `R.eta = log(1+ρ)`, `R.pi` the probability that the parent is in `S` (`0` at a
root), `R.dcoef l c` the numbers `D_v = c_v - ∑ r_i D_i`, `pv G l v = P(v ∈ S)`, `R.excess p` the excess
`h_v = max(0, p_v - ∑ h_i)`.  3.6 (telescoping) is `FPL.telescope` in `FPL/HardCore/Telescope.lean`.

S is claimed, not established.
-/

open Finset
open scoped Classical

namespace FPL.HardCore

variable {V : Type} [Fintype V]

/-- Roots can be chosen freely, one in every component of a forest. -/
theorem exists_rooting (G : SimpleGraph V) (hG : G.IsAcyclic) (o : G.ConnectedComponent → V)
    (ho : ∀ c, G.connectedComponentMk (o c) = c) :
    ∃ R : Rooting G, ∀ v, R.isRoot v ↔ v = o (G.connectedComponentMk v) :=
  Core.exists_rooting G hG o ho

/-- **[3.1] Root recursion.** For a rooting `R`, an activity `l > 0` and a vertex `v`:
(a) given `S` outside the subtree of `v`, with the parent of `v` vacant, `v ∈ S` has probability `r_v` (the
condition has positive probability); with the parent occupied it has probability `0`;
(b) `0 < ρ_v ≤ λ`, `0 < r_v ≤ q`, and `ρ_v = λ` exactly when `v` has no child;
(c) `p_v = (1 - π_v) r_v`, `p_v/ρ_v = (1-π_v)(1-r_v) = 1 - π_v - p_v`, `0 < p_v ≤ r_v`;
(d) `S` is built from independent coins `ξ_v` with success probabilities `r_v`, from the roots down. -/
theorem prob_root_of_subtree (G : SimpleGraph V) (R : Rooting G) {l : ℝ} (hl : 0 < l) (v : V) :
    (∀ T : Finset V, IsInd G T → Disjoint T (R.below v) → (∀ u, R.par v = some u → u ∉ T) →
      0 < pr (hc G l) (fun S => S \ R.below v = T) ∧
      pr (hc G l) (fun S => v ∈ S ∧ S \ R.below v = T) = R.r l v * pr (hc G l) (fun S => S \ R.below v = T)) ∧
    (∀ (u : V) (T : Finset V), R.par v = some u → u ∈ T →
      pr (hc G l) (fun S => v ∈ S ∧ S \ R.below v = T) = 0) ∧
    (0 < R.rho l v ∧ R.rho l v ≤ l ∧ 0 < R.r l v ∧ R.r l v ≤ qq l ∧ (R.rho l v = l ↔ R.ch v = ∅)) ∧
    (pv G l v = (1 - R.pi l v) * R.r l v ∧ pv G l v / R.rho l v = (1 - R.pi l v) * (1 - R.r l v) ∧
      pv G l v / R.rho l v = 1 - R.pi l v - pv G l v ∧ 0 < pv G l v ∧ pv G l v ≤ R.r l v) ∧
    ∃ Φ : (V → Bool) → Finset V,
      (∀ ξ w, w ∈ Φ ξ ↔ ξ w = true ∧ ∀ u, R.par w = some u → u ∉ Φ ξ) ∧
      ∀ T, hc G l T = ∑ ξ : V → Bool, if Φ ξ = T then ∏ w, (if ξ w then R.r l w else 1 - R.r l w) else 0 := by
  have hc1 := marginal_eq G R hl v
  refine ⟨fun T hT hTv hp => ⟨?_, ?_⟩, fun u T hu huT => ?_,
    ⟨Core.rho_pos R hl v, Core.rho_le R hl v, Core.r_pos R hl v, Core.r_le_qq R hl v, Core.rho_eq_iff R hl v⟩,
    ⟨hc1.1, hc1.2.1, hc1.2.2.1, hc1.2.2.2.1, hc1.2.2.2.2.1⟩, s2_1d G R hl⟩
  · -- `S = T` is one way to have `S \ V_v = T`
    refine sum_pos' (fun S _ => ?_) ⟨T, mem_univ _, ?_⟩
    · split_ifs
      exacts [Core.hc_nonneg G hl S, le_rfl]
    · rw [ite_eq_left (sdiff_eq_self_of_disjoint hTv), hc, ite_eq_left hT]
      exact div_pos (pow_pos hl _) (Core.Z_pos G hl)
  · set f : Finset V → ℝ := fun S => if S \ R.below v = T then 1 else 0 with hf
    have h := Core.ex_occ R hl v f
      (fun w hw S => by simp only [hf, insert_sdiff_of_mem S hw])
      (fun S u hu huS => by
        refine ite_eq_right fun e => hp u hu ?_
        rw [← e]
        exact mem_sdiff.2 ⟨huS, Core.par_not_below R hu⟩)
    have e1 : pr (hc G l) (fun S => v ∈ S ∧ S \ R.below v = T)
        = ex (hc G l) (fun S => if v ∈ S then f S else 0) := by
      rw [Core.pr_eq_ex]
      exact Core.ex_congr G fun S _ => by
        by_cases h1 : v ∈ S <;> by_cases h2 : S \ R.below v = T <;> simp [hf, h1, h2]
    have e2 : pr (hc G l) (fun S => S \ R.below v = T) = ex (hc G l) f := by
      rw [Core.pr_eq_ex]
      exact Core.ex_congr G fun S _ => by simp only [hf]; split_ifs <;> rfl
    rw [e1, e2, h]
  · refine sum_eq_zero fun S _ => ?_
    split_ifs with h
    · refine Core.hc_eq_zero G fun hI => ?_
      have huS : u ∈ S := by
        rw [← h.2] at huT
        exact (mem_sdiff.1 huT).1
      exact hI v h.1 u huS ((R.adj_iff v u).2 (Or.inl hu))
    · rfl

/-- **[3.2](a) The mean size as a function of the activity.** In a finite graph with at least one vertex, `E|S|`
is continuous and strictly increasing in the activity, from `0` to `α`. -/
theorem mean_strictMono (G : SimpleGraph V) (hn : 0 < Fintype.card V) :
    ContinuousOn (meanS G) (Set.Ioi 0) ∧ StrictMonoOn (meanS G) (Set.Ioi 0) ∧
      Filter.Tendsto (meanS G) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      Filter.Tendsto (meanS G) Filter.atTop (nhds (alpha G)) :=
  Coins.s2_2a G hn

/-- **[3.2](a) The activity of a rank.** In a finite graph, for `0 < k < α` exactly one activity `λ_k > 0` has
`E|S| = k`. -/
theorem exists_activity_mean (G : SimpleGraph V) (k : ℕ) (hk : 0 < k) (h : k < alpha G) :
    ∃! l : ℝ, 0 < l ∧ meanS G l = k :=
  Coins.s2_2a' G k hk h

/-- **[3.2](b)** `E|S| ≤ q n` in every finite graph. -/
theorem mean_le (G : SimpleGraph V) {l : ℝ} (hl : 0 < l) : meanS G l ≤ qq l * Fintype.card V :=
  Coins.s2_2b G hl

/-- **[3.3] Variance identity.** For `Y = ∑_{v ∈ S} c_v`, `Y' = ∑_{v ∈ S} c'_v` and `D_v = c_v - ∑ r_i D_i` (sum
over the children): `Cov(Y,Y') = ∑_v p_v (1 - r_v) D_v D'_v`. -/
theorem cov_eq_sum_innovations (G : SimpleGraph V) (R : Rooting G) {l : ℝ} (hl : 0 < l) (c c' : V → ℝ) :
    cov (hc G l) (fun T => ∑ v ∈ T, c v) (fun T => ∑ v ∈ T, c' v) =
      ∑ v, pv G l v * (1 - R.r l v) * R.dcoef l c v * R.dcoef l c' v :=
  Core.cov_eq_sum R hl c c'

/-- **[3.4], first sentence.** A heaviest independent set exists. -/
theorem exists_heaviest (G : SimpleGraph V) (l : ℝ) : ∃ A, Heaviest G l A :=
  s2_heaviest G l

/-- **[3.4], second sentence.** In a forest a heaviest set has weight `W ≥ E|S|/2`. -/
theorem half_mean_le_heaviest (G : SimpleGraph V) (hG : G.IsAcyclic) {l : ℝ} (hl : 0 < l) (A : Finset V)
    (hA : Heaviest G l A) : meanS G l / 2 ≤ wt G l A :=
  Coins.e2_1 G hG hl A hA

/-- **[3.4], third sentence.** In a forest every heaviest set is in class L. -/
theorem classL_of_heaviest (G : SimpleGraph V) (hG : G.IsAcyclic) {l : ℝ} (hl : 0 < l) (A : Finset V)
    (hA : Heaviest G l A) : ClassL G A :=
  Coins.s5_2 G hG hl A hA

/-- **[3.5] The weight of a heaviest set is the sum of the excesses.** `W = ∑_v h_v`.  With `G_v = ∑ h_i` over
the children: (a) `v ∈ A` gives `G_v ≤ p_v` and `h_v = p_v - G_v`; (b) `v ∉ A` with parent outside `A` (or a root)
gives `p_v ≤ G_v` and `h_v = 0`. -/
theorem heaviest_eq_sum_excess (G : SimpleGraph V) (R : Rooting G) {l : ℝ} (A : Finset V)
    (hA : Heaviest G l A) :
    wt G l A = ∑ v, R.excess (pv G l) v ∧
    (∀ v ∈ A, ∑ i ∈ R.ch v, R.excess (pv G l) i ≤ pv G l v ∧
      R.excess (pv G l) v = pv G l v - ∑ i ∈ R.ch v, R.excess (pv G l) i) ∧
    (∀ v ∉ A, (∀ u, R.par v = some u → u ∉ A) →
      pv G l v ≤ ∑ i ∈ R.ch v, R.excess (pv G l) i ∧ R.excess (pv G l) v = 0) :=
  Core.heaviest_eq_sum_excess R hA

end FPL.HardCore

#print axioms FPL.HardCore.exists_rooting
#print axioms FPL.HardCore.prob_root_of_subtree
#print axioms FPL.HardCore.mean_strictMono
#print axioms FPL.HardCore.exists_activity_mean
#print axioms FPL.HardCore.mean_le
#print axioms FPL.HardCore.cov_eq_sum_innovations
#print axioms FPL.HardCore.exists_heaviest
#print axioms FPL.HardCore.half_mean_le_heaviest
#print axioms FPL.HardCore.classL_of_heaviest
#print axioms FPL.HardCore.heaviest_eq_sum_excess
