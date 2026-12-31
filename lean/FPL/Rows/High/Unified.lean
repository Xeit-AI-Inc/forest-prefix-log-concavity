import FPL.Case5.Lines
import FPL.Case4
import FPL.Rows.High.Link
import FPL.Rows.High.L0
import FPL.Rows.High.L1
import FPL.Rows.High.L2
import FPL.Rows.High.L3
import FPL.Rows.High.L4
import FPL.Rows.High.L5
import FPL.Rows.High.L6
import FPL.Rows.High.L7
import FPL.Rows.High.L8

namespace FPL.Rows.High

theorem low_count : ([l0, l1, l2, l3, l4, l5, l6, l7, l8].map fun b => b.rows.length).sum = 69 := by decide +kernel

/-- [7.4, low] The same row test as above 1/4, with a certified buffer of 1/400. -/
theorem low_rows_at {l X : ℝ} (hl : 0 < l) (h4 : l < 1/4) (hX : 0 ≤ X)
    (hw : 1 ≤ 2 * qq l * X)
    (hs : 1 < qq l * (Real.sqrt (2 * qq l * X) + 3 / 2 + 1 / Real.sqrt (2 * qq l * X)))
    (hv : qq l * (1-qq l) * X < 40) : Buffered l X := by
  have hq : 181/2000 < qq l := by
    by_contra! h
    exact hv.not_ge (Low.region_far (q_pos hl) h hw hs)
  have ha : 199/2000 ≤ l := by
    unfold qq at hq
    rw [lt_div_iff₀ (by linarith)] at hq
    linarith
  rcases le_or_gt l (23/200) with h0 | h0
  · exact buffer_of_block l0 ok_l0 rfl (by decide +kernel)
      (by rw [show (l0.l0 : ℝ) = 199/2000 by norm_num [l0]]; linarith)
      (by rw [show (l0.l1 : ℝ) = 23/200 by norm_num [l0]]; linarith) hX hw hs hv
  rcases le_or_gt l (13/100) with h1 | h1
  · exact buffer_of_block l1 ok_l1 rfl (by decide +kernel)
      (by rw [show (l1.l0 : ℝ) = 23/200 by norm_num [l1]]; linarith)
      (by rw [show (l1.l1 : ℝ) = 13/100 by norm_num [l1]]; linarith) hX hw hs hv
  rcases le_or_gt l (4/25) with h2 | h2
  · exact buffer_of_block l2 ok_l2 rfl (by decide +kernel)
      (by rw [show (l2.l0 : ℝ) = 13/100 by norm_num [l2]]; linarith)
      (by rw [show (l2.l1 : ℝ) = 4/25 by norm_num [l2]]; linarith) hX hw hs hv
  rcases le_or_gt l (19/100) with h3 | h3
  · exact buffer_of_block l3 ok_l3 rfl (by decide +kernel)
      (by rw [show (l3.l0 : ℝ) = 4/25 by norm_num [l3]]; linarith)
      (by rw [show (l3.l1 : ℝ) = 19/100 by norm_num [l3]]; linarith) hX hw hs hv
  rcases le_or_gt l (11/50) with h4 | h4
  · exact buffer_of_block l4 ok_l4 rfl (by decide +kernel)
      (by rw [show (l4.l0 : ℝ) = 19/100 by norm_num [l4]]; linarith)
      (by rw [show (l4.l1 : ℝ) = 11/50 by norm_num [l4]]; linarith) hX hw hs hv
  rcases le_or_gt l (47/200) with h5 | h5
  · exact buffer_of_block l5 ok_l5 rfl (by decide +kernel)
      (by rw [show (l5.l0 : ℝ) = 11/50 by norm_num [l5]]; linarith)
      (by rw [show (l5.l1 : ℝ) = 47/200 by norm_num [l5]]; linarith) hX hw hs hv
  rcases le_or_gt l (97/400) with h6 | h6
  · exact buffer_of_block l6 ok_l6 rfl (by decide +kernel)
      (by rw [show (l6.l0 : ℝ) = 47/200 by norm_num [l6]]; linarith)
      (by rw [show (l6.l1 : ℝ) = 97/400 by norm_num [l6]]; linarith) hX hw hs hv
  rcases le_or_gt l (123/500) with h7 | h7
  · exact buffer_of_block l7 ok_l7 rfl (by decide +kernel)
      (by rw [show (l7.l0 : ℝ) = 97/400 by norm_num [l7]]; linarith)
      (by rw [show (l7.l1 : ℝ) = 123/500 by norm_num [l7]]; linarith) hX hw hs hv
  · exact buffer_of_block l8 ok_l8 rfl (by decide +kernel)
      (by rw [show (l8.l0 : ℝ) = 123/500 by norm_num [l8]]; linarith)
      (by rw [show (l8.l1 : ℝ) = 1/4 by norm_num [l8]]; linarith) hX hw hs hv

end FPL.Rows.High

namespace FPL.Sit
open FPL
variable {V : Type} [Fintype V] {G : SimpleGraph V} {k : ℕ} {l : ℝ} {A : Finset V}

lemma low_table (S : Sit G k l A) (h4 : l < 1/4) (h40 : VA G l A < 40) :
    cnt G (k - 1) * cnt G (k + 1) < cnt G k ^ 2 := by
  have hw : 1 ≤ 2 * qq l * XA G l A := by
    have hk : (6 : ℝ) ≤ k := by exact_mod_cast S.k6
    have := S.W_ge
    rw [S.W_eq] at this
    linarith
  obtain ⟨T,r,hv,hJ,hb,hT,-,hF⟩ :=
    Rows.High.low_rows_at S.l0 h4 S.X_pos.le hw S.star h40
  have ht := (Disp.theta_le_low G S.ac S.card_pos S.l0 h4.le A S.hv).trans hT
  refine S.crit (Rows.High.pos_of_valid S.pair _ r hv hJ hb hF ?_ (fun _ => ?_) (Case5.vac_row S))
  · have hB : (Rows.High.sep T 1).Br l = (T : ℝ) := by simp [Rows.High.sep, Rows.High.Bud.Br]
    have hX' : pX (hc G l) (mA G A) = XA G l A := rfl
    rw [S.pe2_eq, hB, hX']
    have := mul_le_mul_of_nonneg_right ht S.V_pos.le
    unfold VA at *
    simp only [Rows.High.sep, Rat.cast_zero, zero_mul, sub_zero, mul_zero, add_zero]
    linarith
  · simp only [Rows.High.sep, Rat.cast_one, one_mul]
    exact S.varm_le h4

/-- [8.C] Split once at V = 40; activity now only picks bounds within each arm. -/
theorem unified (S : Sit G k l A) (h2 : l ≤ 271 / 100) :
    cnt G (k - 1) * cnt G (k + 1) < cnt G k ^ 2 := by
  rcases le_or_gt 40 (VA G l A) with h | h
  · rcases lt_or_ge l (1 / 4) with a | a
    · exact S.low_large a h
    · exact Case5.large S a h2 h
  rcases lt_or_ge l (1 / 4) with a | a
  · exact S.low_table a h
  rcases lt_or_ge l (121 / 100) with b | b
  · exact Case5.separate S a h2 (Or.inl b) h
  rcases lt_or_ge l (251 / 100) with c | c
  · exact Case5.mixed S b c h
  · exact Case5.separate S a h2 (Or.inr c) h

end FPL.Sit
#print axioms FPL.Sit.unified
