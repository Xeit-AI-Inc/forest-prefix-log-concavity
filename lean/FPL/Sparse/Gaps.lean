import FPL.Sparse.Counts
import FPL.Coins.Tower

/-!
# 2.1 at every integer rank

The coin identity for every integer rank.

S is claimed, not established.
-/

open Finset
open scoped Classical

namespace FPL.Sparse
open FPL FPL.Coins.Tower

variable {V : Type} [Fintype V]

/-- `P(|S| = j)` for an integer `j`. -/
noncomputable def PP (G : SimpleGraph V) (l : ℝ) (j : ℤ) : ℝ :=
  ex (hc G l) (fun T => if (T.card : ℤ) = j then 1 else 0)

lemma ex_bin_int (G : SimpleGraph V) {l : ℝ} (hl : 0 < l) {A : Finset V} (hA : IsInd G A) (j : ℤ) :
    ex (hc G l) (fun T => bin (qq l) (mA G A T) (dA A j T)) = PP G l j := by
  obtain ⟨n, rfl⟩ | hj := (le_or_gt 0 j).imp_left Int.eq_ofNat_of_zero_le
  · rw [Coins.Tower.ex_bin G hl hA, ← Coins.Tower.ex_card, PP]
    simp only [Nat.cast_inj]
  · have h1 : ∀ T, bin (qq l) (mA G A T) (dA A j T) = 0 := fun T => by
      rw [bin, ite_eq_right]; simp only [dA]; omega
    have h2 : ∀ T : Finset V, ¬ (T.card : ℤ) = j := fun T => by omega
    simp only [PP, h1, h2, ite_false]

/-- 3.1 (e) as the text states it, for every integer `k` (and every real `τ`). -/
theorem s3_1e_int (G : SimpleGraph V) {l : ℝ} (hl : 0 < l) (A : Finset V) (hA : IsInd G A) (k : ℤ) (τ : ℝ) :
    ex (hc G l) (fun T => Kt τ (qq l) (mA G A T) (dA A k T)) =
      2 * PP G l k - τ * PP G l (k - 1) - τ⁻¹ * PP G l (k + 1) := by
  have h1 : ∀ T, dA A k T - 1 = dA A (k - 1) T := fun T => by simp only [dA]; omega
  have h2 : ∀ T, dA A k T + 1 = dA A (k + 1) T := fun T => by simp only [dA]; omega
  have h3 : (fun T => Kt τ (qq l) (mA G A T) (dA A k T)) = fun T =>
      (2 * bin (qq l) (mA G A T) (dA A k T) + (-τ) * bin (qq l) (mA G A T) (dA A (k - 1) T)) +
        (-τ⁻¹) * bin (qq l) (mA G A T) (dA A (k + 1) T) := by
    funext T
    rw [Kt, h1, h2]; ring
  rw [h3, ex_add, ex_add, ex_mul_left, ex_mul_left, ex_mul_left, ex_bin_int G hl hA, ex_bin_int G hl hA,
    ex_bin_int G hl hA]
  ring

end FPL.Sparse

#print axioms FPL.Sparse.s3_1e_int
