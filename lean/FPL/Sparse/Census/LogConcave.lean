import FPL.Sparse.Product

/-!
# 4.4: strict log-concavity up to a rank is closed under products

For a polynomial with natural coefficients write `a_j` for the coefficient of `x^j`.
* `DownClosed`: `a_{j+1} ≠ 0 → a_j ≠ 0` (no internal zeros, starting at `0`);
* `LC K`: `a_{k-1} a_{k+1} < a_k^2` for every `1 ≤ k ≤ K` with `a_k ≠ 0`.

The product of two polynomials with both properties has both properties: this is the product lemma 4.A
(`FPL.product_lemma`) read for coefficients of polynomials (`mul_closed`).

S is claimed, not established.
-/

namespace FPL.Sparse.LogConcave

open Polynomial Finset

/-- No internal zeros. -/
def DownClosed (p : ℕ[X]) : Prop := ∀ j, p.coeff (j + 1) ≠ 0 → p.coeff j ≠ 0

/-- Strict log-concavity at the ranks `1, …, K` with a coefficient that is not zero. -/
def LC (K : ℕ) (p : ℕ[X]) : Prop :=
  ∀ k, 1 ≤ k → k ≤ K → p.coeff k ≠ 0 → p.coeff (k - 1) * p.coeff (k + 1) < p.coeff k ^ 2

lemma DownClosed.one : DownClosed (1 : ℕ[X]) := fun j h => by
  simp [coeff_one] at h

lemma LC.one (K : ℕ) : LC K (1 : ℕ[X]) := fun k hk _ h => absurd (by simp [coeff_one]; omega) h

lemma conv_eq (p q : ℕ[X]) (n : ℕ) :
    conv (fun j => (p.coeff j : ℝ)) (fun j => (q.coeff j : ℝ)) n = ((p * q).coeff n : ℝ) := by
  simp [conv, coeff_mul]

lemma DownClosed.gaps {r : ℕ[X]} (h : DownClosed r) : NoGaps (fun j => (r.coeff j : ℝ)) := fun j hj =>
  Nat.cast_pos.2 (Nat.pos_of_ne_zero (h j (Nat.cast_pos.1 hj).ne'))

/-- **Closure**: the product lemma 4.A for the coefficients of two polynomials. -/
theorem mul_closed {p q : ℕ[X]} {K : ℕ} (hp : DownClosed p) (hq : DownClosed q) (lp : LC K p) (lq : LC K q) :
    DownClosed (p * q) ∧ LC K (p * q) := by
  have c : ∀ r : ℕ[X], LC K r → Strict K (fun j => (r.coeff j : ℝ)) := fun r h k h1 h2 h0 => by
    have := h k h1 h2 (Nat.cast_pos.1 h0).ne'
    show (r.coeff (k - 1) : ℝ) * r.coeff (k + 1) < (r.coeff k : ℝ) ^ 2
    exact_mod_cast this
  obtain ⟨-, gaps, strict⟩ := product_lemma (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _) hp.gaps hq.gaps
    (c p lp) (c q lq)
  refine ⟨fun j h => ?_, fun k h1 h2 h0 => ?_⟩
  · have := gaps j
    simp only [conv_eq, Nat.cast_pos] at this
    exact (this (Nat.pos_of_ne_zero h)).ne'
  · have h := strict k h1 h2 (by rw [conv_eq]; exact Nat.cast_pos.2 (Nat.pos_of_ne_zero h0))
    rw [conv_eq, conv_eq, conv_eq] at h
    exact_mod_cast h

/-- Up to rank `0` nothing is asked. -/
lemma LC.zero (p : ℕ[X]) : LC 0 p := fun k h1 h2 _ => by omega

lemma DownClosed.mul {p q : ℕ[X]} (hp : DownClosed p) (hq : DownClosed q) : DownClosed (p * q) :=
  (mul_closed hp hq (LC.zero p) (LC.zero q)).1

/-- **Closure** of `LC`, from the product lemma 4.A. -/
theorem LC.mul {p q : ℕ[X]} {K : ℕ} (hp : DownClosed p) (hq : DownClosed q) (lp : LC K p) (lq : LC K q) :
    LC K (p * q) :=
  (mul_closed hp hq lp lq).2

end FPL.Sparse.LogConcave

#print axioms FPL.Sparse.LogConcave.mul_closed
#print axioms FPL.Sparse.LogConcave.LC.mul
