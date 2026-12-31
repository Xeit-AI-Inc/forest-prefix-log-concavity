import FPL.Situation
import FPL.Coin.Uses
import FPL.Rows.Low.Cover
import FPL.Vac.Dense.Closed

/-!
# 8.1: the lower-activity part of the coin argument

The region inequality (*) comes from 4.3. For V below 40 the same
inequality locates the point in an ordinary row (Rows.High.Unified).

S is claimed, not established.
-/

open FPL.Rows
open Finset
open scoped Classical

namespace FPL

/-- **[8.1] Room at 40**, without a rank: `0 < q < 1/5`, `w ≥ 1`, `q(√w + 3/2 + 1/√w) > 1` and `(1-q)w/2 ≥ 40` give
`g(q)·(1-q)w/2 ≥ 3 + 18κ`.  (`w = 2W`, so `(1-q)w/2 = V`.) -/
theorem room_at_40 {q w : ℝ} (hq0 : 0 < q) (hq5 : q < 1 / 5) (h1 : 1 ≤ w)
    (h : 1 < q * (Real.sqrt w + 3 / 2 + 1 / Real.sqrt w)) (h40 : 40 ≤ (1 - q) * (w / 2)) :
    3 + 18 * (q * (1 - q)) ≤ gLow q * ((1 - q) * (w / 2)) := by
  have hp : 0 < 1 + q := by linarith
  have e : gLow q * ((1 - q) * (w / 2)) = q * (3 - 5 * q) / (2 * (1 + q)) * (w / 2) := by
    rw [← gLow_mul hq0 (by linarith)]; ring
  rcases le_or_gt (181 / 2000 : ℝ) q with a | a
  · have ge : gLow q = q * (3 - 5 * q) / (2 * (1 + q)) / (1 - q) := by
      rw [← gLow_mul hq0 (by linarith)]
      have : (1 - q) ≠ 0 := by linarith
      field_simp
    have t0 : 0 < 1 - q := by linarith
    have g0 : 0 ≤ gLow q := by
      rw [ge]; exact div_nonneg (div_nonneg (mul_nonneg hq0.le (by linarith)) (by linarith)) t0.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h40 g0)
    rw [ge, div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 a) (sub_nonneg.2 hq5.le), pow_pos hq0 3, pow_pos hq0 4,
      mul_nonneg (pow_pos hq0 3).le (sub_nonneg.2 hq5.le)]
  · have s9 := Low.far hq0 a.le h1 h
    set s := Real.sqrt w with hs
    have hs2 : s ^ 2 = w := Real.sq_sqrt (by linarith)
    have s0 : 0 < s := by linarith
    have i2 : 1 / s ≤ 0.106 := by
      rw [div_le_iff₀ s0]; norm_num at s9 ⊢; linarith
    have h2 : 1 - 1.606 * q ≤ q * s := by
      have t := mul_le_mul_of_nonneg_left i2 hq0.le
      have e : q * (s + 3 / 2 + 1 / s) = q * s + 3 / 2 * q + q * (1 / s) := by ring
      have n : (1.606 : ℝ) * q = 3 / 2 * q + q * 0.106 := by ring
      linarith
    have sq : (1 - 1.606 * q) ^ 2 ≤ q ^ 2 * w := by
      rw [← hs2, ← mul_pow]
      exact pow_le_pow_left₀ (by norm_num; linarith) h2 2
    rw [e]
    have q2 : 0 < 4 * q * (1 + q) := by positivity
    have main : (3 + 18 * (q * (1 - q))) * (4 * q * (1 + q)) ≤ (3 - 5 * q) * (1 - 1.606 * q) ^ 2 := by
      have l1 : (3 + 18 * (q * (1 - q))) ≤ 3 + 18 * (181 / 2000 * (1 - 181 / 2000)) := by nlinarith
      have l2 : 4 * q * (1 + q) ≤ 4 * (181 / 2000) * (1 + 181 / 2000) := by nlinarith
      have l3 : 3 - 5 * (181 / 2000) ≤ 3 - 5 * q := by linarith
      have l4 : (1 - 1.606 * (181 / 2000)) ^ 2 ≤ (1 - 1.606 * q) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) 2
      calc (3 + 18 * (q * (1 - q))) * (4 * q * (1 + q))
          ≤ (3 + 18 * (181 / 2000 * (1 - 181 / 2000))) * (4 * (181 / 2000) * (1 + 181 / 2000)) :=
            mul_le_mul l1 l2 q2.le (by norm_num)
        _ ≤ (3 - 5 * (181 / 2000)) * (1 - 1.606 * (181 / 2000)) ^ 2 := by norm_num
        _ ≤ (3 - 5 * q) * (1 - 1.606 * q) ^ 2 := mul_le_mul l3 l4 (by norm_num) (by linarith)
    have main2 : (3 - 5 * q) * (1 - 1.606 * q) ^ 2 ≤ (3 - 5 * q) * (q ^ 2 * w) :=
      mul_le_mul_of_nonneg_left sq (by linarith)
    refine le_of_mul_le_mul_right ((main.trans main2).trans (le_of_eq ?_)) q2
    field_simp
    ring

section
namespace Sit
variable {V : Type} [Fintype V] {G : SimpleGraph V} {k : ℕ} {l : ℝ} {A : Finset V}

/-- `(*)` for `w = 2W`, from 4.3 and `W ≥ k/2`. -/
lemma star (S : Sit G k l A) :
    1 < qq l * (Real.sqrt (2 * qq l * XA G l A) + 3 / 2 + 1 / Real.sqrt (2 * qq l * XA G l A)) := by
  have hk : (6 : ℝ) ≤ k := by exact_mod_cast S.k6
  have hw : (k : ℝ) ≤ 2 * qq l * XA G l A := by
    have := S.W_ge; rw [S.W_eq] at this; linarith
  have h := S.q_gt
  have hs0 : 0 < Real.sqrt k := Real.sqrt_pos.2 (by linarith)
  rw [div_lt_iff₀ (by positivity)] at h
  have hm := Low.sqrt_add_inv_mono (by linarith : (1 : ℝ) ≤ k) hw
  exact h.trans_le (mul_le_mul_of_nonneg_left (by linarith) (q_pos S.l0).le)

/-- The small-activity part of the large-variance case. -/
lemma low_large (S : Sit G k l A) (h4 : l < 1 / 4) (hV : 40 ≤ VA G l A) :
    cnt G (k - 1) * cnt G (k + 1) < cnt G k ^ 2 := by
  have hq0 := q_pos S.l0
  have hq5 := q_lt_fifth S.l0 h4
  have hs := S.star
  have hk6 : (6 : ℝ) ≤ k := by exact_mod_cast S.k6
  have hw : (k : ℝ) ≤ 2 * qq l * XA G l A := by
    have := S.W_ge; rw [S.W_eq] at this; linarith
  have eV : (1 - qq l) * (2 * qq l * XA G l A / 2) = VA G l A := by unfold VA; ring
  have room := room_at_40 hq0 hq5 (by linarith) hs (by rw [eV]; exact hV)
  rw [eV] at room
  have vac := (Vac.vacancy_closed S.ac S.l0 S.cls).1
  have c0 := (Vac.vacancy_closed S.ac S.l0 S.cls).2
  have vac' : pvac (hc G l) (mA G A) (qq l) ≤
      Real.exp (-(Vac.aex (Vac.th (qq l)) (qq l) * pX (hc G l) (mA G A))) := by
    refine vac.trans (Real.exp_le_exp.2 ?_)
    have := mul_nonneg c0 (show (0 : ℝ) ≤ (N3 G : ℝ) from Nat.cast_nonneg _)
    change _ ≤ -(Vac.aex (Vac.th (qq l)) (qq l) * XA G l A)
    linarith
  refine S.crit (Coin.pK_pos_low18 S.pair hV ?_ (S.varm_le h4) vac' (Vac.aex_low hq0 hq5.le))
  rw [S.pe2_eq]
  have e : qq l * (1 - qq l) * pX (hc G l) (mA G A) = VA G l A := rfl
  have := mul_le_mul_of_nonneg_right (S.one_sub_theta h4) S.V_pos.le
  rw [e]; linarith


end Sit
end

end FPL

#print axioms FPL.room_at_40
#print axioms FPL.Sit.low_large
