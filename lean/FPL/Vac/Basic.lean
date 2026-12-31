import FPL.Vac.Low
import FPL.Vac.Prod
import FPL.Vac.Main
import FPL.Rows.Base
import FPL.HardCore.Law

/-!
# 5.4 and 5.5(a): vacancy

`E t^m` with `t = 1 - q` is the probability that `S` misses `A`.  `g0 q = -log(1-q)/q`, `g1 q = (1+q) log(1+q)/q`,
`N3 G` the number of components with at least three vertices, `wt = W(A) = qX`.  5.5(b) and (c) are in
`FPL/Vac/Dense/`, 5.5(s) in `FPL/Vac/Interval.lean`.

S is claimed, not established.
-/

open FPL.Rows
open Finset
open scoped Classical

namespace FPL.Vac

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- The hypothesis (H) of the vacancy theorem at activity `l` with the number `θ'`:
`θ' x ≤ (1 + q e^{-x}) log(1 + t(e^x - 1))` for all `x ≥ 0`. -/
def Hyp (l θ' : ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → θ' * x ≤ (1 + qq l * Real.exp (-x)) * Real.log (1 + (1 - qq l) * (Real.exp x - 1))

/-- **[5.4] Vacancy theorem.** Let `0 ≤ θ' ≤ 1` satisfy (H).  Then for every forest and every `A` in class L:
`E t^m ≤ exp(-θ' g₁ W - c N₃)` with `c = log(1+q) - θ' (q/(1+q)) (2g₁ - g₀)`.
(`g₁ W = (1+q) log(1+q) X`, since `W = qX`.) -/
theorem vacancy (hG : G.IsAcyclic) {l : ℝ} (hl : 0 < l) {A : Finset V} (hA : ClassL G A) {θ' : ℝ}
    (h0 : 0 ≤ θ') (h1 : θ' ≤ 1) (hH : Hyp l θ') :
    ex (hc G l) (fun T => (1 - qq l) ^ mA G A T) ≤
      Real.exp (-(θ' * g1 (qq l) * wt G l A) -
        (Real.log (1 + qq l) - θ' * (qq l / (1 + qq l)) * (2 * g1 (qq l) - g0 (qq l))) * N3 G) :=
  Vac.Tree.vacancy hG hl hA h0 h1 hH

/-- **[5.5](a) Vacancy at low activity.** If `q ≤ 1/5`, then for every forest and every `A` in class L:
`E t^m ≤ t^{(1 - q/2) X}`, hence `E t^m ≤ t^{(9/10) X}`. -/
theorem vacancy_low (hG : G.IsAcyclic) {l : ℝ} (hl : 0 < l) (hq : qq l ≤ 1 / 5) {A : Finset V}
    (hA : ClassL G A) :
    ex (hc G l) (fun T => (1 - qq l) ^ mA G A T) ≤ (1 - qq l) ^ ((1 - qq l / 2) * XA G l A) ∧
    ex (hc G l) (fun T => (1 - qq l) ^ mA G A T) ≤ (1 - qq l) ^ (9 / 10 * XA G l A) := by
  have h := vacancy_half hG hl hq hA
  refine ⟨h, h.trans ?_⟩
  have hq0 : 0 < qq l := by unfold qq; positivity
  have hX : 0 ≤ XA G l A := Av.ex_nonneg (HardCore.s2_law G hl) fun _ => Nat.cast_nonneg _
  refine Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) ?_
  nlinarith

end FPL.Vac

#print axioms FPL.Vac.vacancy
#print axioms FPL.Vac.vacancy_low
