import FPL.Coin.Pair
import FPL.Coin.OneStep

/-!
# 6.4: the two uses of the coin step for a forest

6.4 in the vocabulary of the rows (`FPL.Pair`, `pX`, `pe2`, `var`, `pvac`, `pK`), so that Case 4 and Case 5 can use it
where `q(1-q) E m ≥ 40`.

* `pK_pos_low18`: 6.4 (low), with the room `3 + 18κ`, used by Case 4.
* `pK_pos_dense_one`: 6.4 (dense), used by Case 5.

S is claimed, not established.
-/

namespace FPL.Coin

open Real FPL

variable {Ω : Type} [Fintype Ω] {Pr : Ω → ℝ} {m : Ω → ℕ} {d : Ω → ℤ} {q : ℝ}

/-- **[6.4] (low), for a pair.** `E e = 0`, `V ≥ 40`, `E e² + 3 + 18κ ≤ V`, `Var m ≤ X` and
`E t^m ≤ exp(-aX)` with `a ≥ (3/5)ℓ + (3/10)κ` give `E K(m,d) > 0`. -/
theorem pK_pos_low18 (hP : Pair Pr m d q) {a : ℝ}
    (hV : 40 ≤ q * (1 - q) * pX Pr m)
    (hθ : pe2 Pr m d q + (3 + 18 * (q * (1 - q))) ≤ q * (1 - q) * pX Pr m)
    (hω : FPL.var Pr (fun x => (m x : ℝ)) ≤ pX Pr m)
    (hvac : pvac Pr m q ≤ exp (-(a * pX Pr m)))
    (ha : 3 / 5 * -log (1 - q) + 3 / 10 * (q * (1 - q)) ≤ a) :
    0 < pK 1 Pr m d q := by
  have key := coin_low Pr hP.law.nonneg hP.law.sum_one m d (X := pX Pr m) hP.q0 hP.q1 rfl (by
      have h := hP.e_zero
      unfold FPL.ex at h
      exact Eq.trans (Finset.sum_congr rfl fun _ _ => by ring) h)
    hV (by
      have e : ∑ ω, Pr ω * ((d ω : ℝ) - q * m ω) ^ 2 = pe2 Pr m d q := by
        unfold pe2 FPL.ex
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e]; exact hθ)
    (by rw [← sum_var]; exact hω) hvac ha
  unfold pK FPL.ex
  simpa only [K_eq_Kt] using key

/-- **[6.4] (dense), for a pair.** `E e = 0`, `V ≥ 40`, `E e² + (κ/5) Var m ≤ B·V` with `B ≤ 7/8` and
`E t^m ≤ exp(-aX)` with `a ≥ ℓ/4 + (3/10)κ` give `E K(m,d) > 0`.  (The coin step allows `B ≤ 37/40`.) -/
theorem pK_pos_dense_one (hP : Pair Pr m d q) {B a : ℝ}
    (hV : 40 ≤ q * (1 - q) * pX Pr m)
    (hjoint : pe2 Pr m d q + q * (1 - q) / 5 * FPL.var Pr (fun x => (m x : ℝ))
      ≤ B * (q * (1 - q) * pX Pr m))
    (hB : B ≤ 7 / 8)
    (hvac : pvac Pr m q ≤ exp (-(a * pX Pr m)))
    (ha : 1 / 4 * -log (1 - q) + 3 / 10 * (q * (1 - q)) ≤ a) :
    0 < pK 1 Pr m d q := by
  have key := coin_dense Pr hP.law.nonneg hP.law.sum_one m d (X := pX Pr m) (B := B) (a := a)
    hP.q0 hP.q1 rfl (by
      have h := hP.e_zero
      unfold FPL.ex at h
      refine Eq.trans (Finset.sum_congr rfl fun _ _ => by ring) h)
    hV (by
      have e : ∑ ω, Pr ω * (((d ω : ℝ) - q * m ω) ^ 2
            + 1 / 5 * (q * (1 - q)) * ((m ω : ℝ) - pX Pr m) ^ 2)
          = pe2 Pr m d q + q * (1 - q) / 5 * FPL.var Pr (fun x => (m x : ℝ)) := by
        rw [sum_var]
        unfold pe2 FPL.ex
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e]; exact hjoint)
    (hB.trans (by norm_num)) hvac ha
  unfold pK FPL.ex
  simpa only [K_eq_Kt] using key

end FPL.Coin

#print axioms FPL.Coin.pK_pos_low18
#print axioms FPL.Coin.pK_pos_dense_one
