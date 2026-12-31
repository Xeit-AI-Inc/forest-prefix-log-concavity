import FPL.Coin.Pointwise
import FPL.Rows.Defs

/-!
# 6 to 7: from the coin step to the vocabulary of the rows

Two lemmas that translate between the coin step of `FPL/Coin/` (Mathlib only) and the vocabulary of the rows
(`FPL.Pair`, `pX`, `var`, `pK`).

S is claimed, not established.
-/

namespace FPL.Coin

open Real FPL

theorem K_eq_Kt (q : ℝ) (m : ℕ) (d : ℤ) : FPL.Coin.K q m d = FPL.Kt 1 q m d := by
  have h : ∀ j, FPL.Coin.bin q m j = FPL.bin q m j := fun _ => rfl
  simp only [FPL.Coin.K, FPL.Kt, h, inv_one, one_mul]

variable {Ω : Type} [Fintype Ω] {Pr : Ω → ℝ} {m : Ω → ℕ} {d : Ω → ℤ} {q : ℝ}

lemma sum_var (Pr : Ω → ℝ) (m : Ω → ℕ) :
    FPL.var Pr (fun x => (m x : ℝ)) = ∑ ω, Pr ω * ((m ω : ℝ) - pX Pr m) ^ 2 := by
  unfold FPL.var FPL.cov FPL.ex pX FPL.ex
  exact Finset.sum_congr rfl fun _ _ => by ring

end FPL.Coin

#print axioms FPL.Coin.K_eq_Kt
#print axioms FPL.Coin.sum_var
