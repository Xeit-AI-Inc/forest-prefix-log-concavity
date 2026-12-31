import FPL.HardCore.Basic

/-!
# 3.1(a) in the form of the text

3.1(a) with one division: the condition has positive probability also when the parent is occupied.  No proof uses this
file; it is the statement of 3.1(a) as the text has it.

S is claimed, not established.
-/

open Finset
open scoped Classical
namespace FPL.HardCore
variable {V : Type} [Fintype V]

/-- **[3.1(a)]** For an independent `T` outside `V_v`: `P(v ∈ S | S \ V_v = T)` is `0` if the parent of `v` is in `T`,
and `r_v` otherwise. -/
theorem cond_prob_root (G : SimpleGraph V) (R : Rooting G) {l : ℝ} (hl : 0 < l) (v : V) (T : Finset V)
    (hT : IsInd G T) (hTv : Disjoint T (R.below v)) :
    0 < pr (hc G l) (fun S => S \ R.below v = T) ∧
    pr (hc G l) (fun S => v ∈ S ∧ S \ R.below v = T) / pr (hc G l) (fun S => S \ R.below v = T) =
      if ∃ u, R.par v = some u ∧ u ∈ T then 0 else R.r l v := by
  have h0 : 0 < pr (hc G l) (fun S => S \ R.below v = T) := by
    refine sum_pos' (fun S _ => ?_) ⟨T, mem_univ _, ?_⟩
    · split_ifs
      exacts [Core.hc_nonneg G hl S, le_rfl]
    · rw [ite_eq_left (sdiff_eq_self_of_disjoint hTv), hc, ite_eq_left hT]
      exact div_pos (pow_pos hl _) (Core.Z_pos G hl)
  obtain ⟨ha, hb, -⟩ := prob_root_of_subtree G R hl v
  refine ⟨h0, ?_⟩
  split_ifs with h
  · obtain ⟨u, hu, huT⟩ := h
    rw [hb u T hu huT, zero_div]
  · rw [(ha T hT hTv fun u hu huT => h ⟨u, hu, huT⟩).2, mul_div_cancel_right₀ _ h0.ne']

/-- **[3.1] Root recursion.** For a rooting `R`, an activity `l > 0` and a vertex `v`:
(a) for an independent `T` outside the subtree of `v`, the condition `S \ V_v = T` has positive probability, and
`P(v ∈ S | S \ V_v = T)` is `0` if the parent of `v` is in `T` and `r_v` otherwise;
(b) `0 < ρ_v ≤ λ`, `0 < r_v ≤ q`, and `ρ_v = λ` exactly when `v` has no child;
(c) `p_v = (1 - π_v) r_v`, `p_v/ρ_v = (1-π_v)(1-r_v) = 1 - π_v - p_v`, `0 < p_v ≤ r_v`;
(d) `S` is built from independent coins `ξ_v` with success probabilities `r_v`, from the roots down. -/
theorem root_recursion (G : SimpleGraph V) (R : Rooting G) {l : ℝ} (hl : 0 < l) (v : V) :
    (∀ T : Finset V, IsInd G T → Disjoint T (R.below v) →
      0 < pr (hc G l) (fun S => S \ R.below v = T) ∧
      pr (hc G l) (fun S => v ∈ S ∧ S \ R.below v = T) / pr (hc G l) (fun S => S \ R.below v = T) =
        if ∃ u, R.par v = some u ∧ u ∈ T then 0 else R.r l v) ∧
    (0 < R.rho l v ∧ R.rho l v ≤ l ∧ 0 < R.r l v ∧ R.r l v ≤ qq l ∧ (R.rho l v = l ↔ R.ch v = ∅)) ∧
    (pv G l v = (1 - R.pi l v) * R.r l v ∧ pv G l v / R.rho l v = (1 - R.pi l v) * (1 - R.r l v) ∧
      pv G l v / R.rho l v = 1 - R.pi l v - pv G l v ∧ 0 < pv G l v ∧ pv G l v ≤ R.r l v) ∧
    ∃ Φ : (V → Bool) → Finset V,
      (∀ ξ w, w ∈ Φ ξ ↔ ξ w = true ∧ ∀ u, R.par w = some u → u ∉ Φ ξ) ∧
      ∀ T, hc G l T = ∑ ξ : V → Bool, if Φ ξ = T then ∏ w, (if ξ w then R.r l w else 1 - R.r l w) else 0 :=
  ⟨fun T hT hTv => cond_prob_root G R hl v T hT hTv, (prob_root_of_subtree G R hl v).2.2⟩

end FPL.HardCore
#print axioms FPL.HardCore.cond_prob_root
#print axioms FPL.HardCore.root_recursion
