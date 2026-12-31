import FPL.Rows.High.S0
import FPL.Rows.High.S1
import FPL.Rows.High.S2
import FPL.Rows.High.S3
import FPL.Rows.High.S4
import FPL.Rows.High.S5
import FPL.Rows.High.S6
import FPL.Rows.High.S9
import FPL.Rows.High.J0
import FPL.Rows.High.J1
import FPL.Rows.High.J2
import FPL.Rows.High.J3
import FPL.Rows.High.J4
import FPL.Rows.High.J5
import FPL.Rows.High.J6
import FPL.Rows.High.J7
import FPL.Rows.High.J8
import FPL.Rows.High.J9
import FPL.Rows.High.J10
import FPL.Rows.High.K0
import FPL.Rows.High.K1
import FPL.Rows.High.K2

/-!
# 7.4: the rows from activity `1/4` on, in two statements

S is **claimed, not established**.

All rows from activity `1/4` on have one form (`FPL/Rows/High/Form.lean`), one checker and one soundness theorem
(`FPL/Rows/High/Check.lean`), and one region `Dom`: the points `(λ, X)` with `W = qX ≥ 3`, `W ≥ 4` if `λ ≤ 33/100`,
`V = κX < 40`, and the size bound of 5.8 if `λ ≥ 163/100`.  **The activity alone chooses the budget**:

* `sep_rows_at`: for `1/4 ≤ λ < 121/100` and for `251/100 ≤ λ`, at every point of `Dom` some row satisfies the
  hypothesis of the row lemma with the two separate bounds `Θ(λ)`, `Ω(λ)` of 5.6(a);
* `joint_rows_at`: for `121/100 ≤ λ < 251/100`, at every point of `Dom` some row satisfies it with the joint budget (M)
  of 5.6(b).

Beyond `268/100` the region is empty (`dom_empty`).  No pair of vacancy numbers, no interval of activities, no rank
and no border in `V` belongs to a statement: every budget is taken at the point.  (Inside the joint table the blocks
`j0` to `j10` serve `V < 6` and `k0`, `k1` serve `V ≥ 6`; this is data of the table, as the ranges of activities are.)
-/
open Finset
open scoped Classical
namespace FPL.Rows.High
open FPL

/-- The blocks of the rows with two separate budgets: `[1/4, 121/100]` in seven ranges, and `[251/100, 268/100]`. -/
def sepBlocks : List Block := [s0, s1, s2, s3, s4, s5, s6, s9]
/-- The blocks of the rows with the joint budget; they fill `[121/100, 251/100]`. -/
def jointBlocks : List Block := [j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, j10, k0, k1, k2]
/-- The number of rows of the two tables. -/
theorem row_count : (sepBlocks.map fun b => b.rows.length).sum = 66 ∧
    (jointBlocks.map fun b => b.rows.length).sum = 90 := by decide +kernel

/-- The bound of `θ` of 5.6(a) at the activity `l`, on the pieces the rows use. -/
noncomputable def thetaAt (l : ℝ) : ℚ :=
  if l ≤ 33 / 100 then 7 / 10 else if l ≤ 35 / 100 then 13 / 20 else if l ≤ 1 / 2 then 123 / 200 else 111 / 200
/-- The bound of `ω` of 5.6(a) at the activity `l`. -/
noncomputable def omegaAt (l : ℝ) : ℚ := if l ≤ 1 / 2 then 7 / 8 else 8 / 5

/-- The region of all rows from activity `1/4` on. -/
def Dom (l X : ℝ) : Prop :=
  3 ≤ qq l * X ∧ (l ≤ 33 / 100 → 4 ≤ qq l * X) ∧ qq l * (1 - qq l) * X < 40 ∧
    (163 / 100 ≤ l → 2 / 3 ≤ (84 / (100 * l) - 31 / 100) * (qq l * X))

/-- From activity `268/100` on the size bound leaves no point with `V < 40`. -/
lemma dom_empty {l X : ℝ} (h : 268 / 100 < l) (R : Dom l X) : False := by
  obtain ⟨r1, -, r3, r5⟩ := R
  have hl : 0 < l := by linarith
  have q0 := q_pos hl
  have s := r5 (by linarith)
  have W0 : 0 ≤ qq l * X := by linarith
  have k58 : 84 / (100 * l) - 31 / 100 ≤ 84 / (100 * (268 / 100)) - 31 / 100 := by
    have : 84 / (100 * l) ≤ 84 / (100 * (268 / 100)) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have W : 194 ≤ qq l * X := by
    have := s.trans (mul_le_mul_of_nonneg_right k58 W0)
    norm_num at this; linarith
  -- `V = (1-q) W = W/(1+λ)`
  have t : 1 - qq l = 1 / (1 + l) := one_sub_q hl
  have top : l < 84 / 31 := by
    by_contra hc
    have hc' := not_lt.1 hc
    have : 84 / (100 * l) - 31 / 100 ≤ 0 := by
      rw [sub_nonpos, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have := mul_nonpos_of_nonpos_of_nonneg this W0
    linarith
  have V : qq l * (1 - qq l) * X = (qq l * X) / (1 + l) := by rw [t]; ring
  rw [V, div_lt_iff₀ (by linarith)] at r3
  linarith

/-- A block with two separate budgets: a row of it at a point of its range and region. -/
lemma sep_of_block (b : Block) (ok : b.ok = true) (Θ Ω : ℚ) (hB : b.B = sep Θ Ω) {l X : ℝ} (lo : (b.l0 : ℝ) ≤ l)
    (hi : l ≤ b.l1) (Rg : Reg b.R l X) (hX : 0 ≤ X) (hΘ : thetaAt l = Θ) (hΩ : omegaAt l = Ω) :
    ∃ r : Row, 0 ≤ r.v ∧ 0 ≤ r.J ∧ 0 ≤ r.b ∧
      ∀ (m : ℕ) (d : ℤ), H (sep (thetaAt l) (omegaAt l)) r l X < G (sep (thetaAt l) (omegaAt l)) r (qq l) m d := by
  obtain ⟨r, -, h⟩ := row_at_of_block b ok lo hi Rg hX
  refine ⟨r, ?_⟩
  rw [hΘ, hΩ, ← hB]
  exact h

/-- **7.4 (rows with two separate budgets)**: for `1/4 ≤ λ < 121/100` and for `251/100 ≤ λ`, at every point of the
region some row satisfies the hypothesis of the row lemma 7.1, with the bounds of 5.6(a) at the activity of the point. -/
theorem sep_rows_at {l X : ℝ} (h4 : 1 / 4 ≤ l) (hout : l < 121 / 100 ∨ 251 / 100 ≤ l) (hX : 0 ≤ X) (R : Dom l X) :
    ∃ r : Row, 0 ≤ r.v ∧ 0 ≤ r.J ∧ 0 ≤ r.b ∧
      ∀ (m : ℕ) (d : ℤ), H (sep (thetaAt l) (omegaAt l)) r l X < G (sep (thetaAt l) (omegaAt l)) r (qq l) m d := by
  have hl : 0 < l := by linarith
  have top : l ≤ 268 / 100 := by
    by_contra h; exact dom_empty (not_le.1 h) R
  obtain ⟨r1, r2, r3, r5⟩ := R

  rcases le_or_gt l (33 / 100) with e0 | e0
  · exact sep_of_block s0 ok_s0 (7/10) (7/8) rfl
      (by rw [show (s0.l0 : ℝ) = 1 / 4 by norm_num [s0]]; linarith)
      (by rw [show (s0.l1 : ℝ) = 33 / 100 by norm_num [s0]]; linarith)
      (by
        refine ⟨?_, ?_, ?_, r5⟩
        · rw [show (s0.R.w0 : ℝ) = 4 by norm_num [s0]]; exact r2 e0
        · rw [show (s0.R.v0 : ℝ) = 0 by norm_num [s0]]; exact (mul_nonneg (mul_nonneg (q_pos hl).le (by linarith [q_lt_one hl])) hX)
        · rw [show (s0.R.v1 : ℝ) = 40 by norm_num [s0]]; exact r3) hX
      (by unfold thetaAt; rw [ite_eq_left e0]) (by unfold omegaAt; rw [ite_eq_left (by linarith)])
  rcases le_or_gt l (35 / 100) with e1 | e1
  · exact sep_of_block s1 ok_s1 (13/20) (7/8) rfl
      (by rw [show (s1.l0 : ℝ) = 33 / 100 by norm_num [s1]]; linarith)
      (by rw [show (s1.l1 : ℝ) = 35 / 100 by norm_num [s1]]; linarith)
      (by
        refine ⟨?_, ?_, ?_, r5⟩
        · rw [show (s1.R.w0 : ℝ) = 3 by norm_num [s1]]; exact r1
        · rw [show (s1.R.v0 : ℝ) = 0 by norm_num [s1]]; exact (mul_nonneg (mul_nonneg (q_pos hl).le (by linarith [q_lt_one hl])) hX)
        · rw [show (s1.R.v1 : ℝ) = 40 by norm_num [s1]]; exact r3) hX
      (by unfold thetaAt; rw [ite_eq_right (by linarith), ite_eq_left e1]) (by unfold omegaAt; rw [ite_eq_left (by linarith)])
  rcases le_or_gt l (1 / 2) with e2 | e2
  · exact sep_of_block s2 ok_s2 (123/200) (7/8) rfl
      (by rw [show (s2.l0 : ℝ) = 35 / 100 by norm_num [s2]]; linarith)
      (by rw [show (s2.l1 : ℝ) = 1 / 2 by norm_num [s2]]; linarith)
      (by
        refine ⟨?_, ?_, ?_, r5⟩
        · rw [show (s2.R.w0 : ℝ) = 3 by norm_num [s2]]; exact r1
        · rw [show (s2.R.v0 : ℝ) = 0 by norm_num [s2]]; exact (mul_nonneg (mul_nonneg (q_pos hl).le (by linarith [q_lt_one hl])) hX)
        · rw [show (s2.R.v1 : ℝ) = 40 by norm_num [s2]]; exact r3) hX
      (by unfold thetaAt; rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left e2]) (by unfold omegaAt; rw [ite_eq_left (by linarith)])
  rcases le_or_gt l (71 / 100) with e3 | e3
  · exact sep_of_block s3 ok_s3 (111/200) (8/5) rfl
      (by rw [show (s3.l0 : ℝ) = 1 / 2 by norm_num [s3]]; linarith)
      (by rw [show (s3.l1 : ℝ) = 71 / 100 by norm_num [s3]]; linarith)
      (by
        refine ⟨?_, ?_, ?_, r5⟩
        · rw [show (s3.R.w0 : ℝ) = 3 by norm_num [s3]]; exact r1
        · rw [show (s3.R.v0 : ℝ) = 0 by norm_num [s3]]; exact (mul_nonneg (mul_nonneg (q_pos hl).le (by linarith [q_lt_one hl])) hX)
        · rw [show (s3.R.v1 : ℝ) = 40 by norm_num [s3]]; exact r3) hX
      (by unfold thetaAt; rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]) (by unfold omegaAt; rw [ite_eq_right (by linarith)])
  rcases le_or_gt l (96 / 100) with e4 | e4
  · exact sep_of_block s4 ok_s4 (111/200) (8/5) rfl
      (by rw [show (s4.l0 : ℝ) = 71 / 100 by norm_num [s4]]; linarith)
      (by rw [show (s4.l1 : ℝ) = 96 / 100 by norm_num [s4]]; linarith)
      (by
        refine ⟨?_, ?_, ?_, r5⟩
        · rw [show (s4.R.w0 : ℝ) = 3 by norm_num [s4]]; exact r1
        · rw [show (s4.R.v0 : ℝ) = 0 by norm_num [s4]]; exact (mul_nonneg (mul_nonneg (q_pos hl).le (by linarith [q_lt_one hl])) hX)
        · rw [show (s4.R.v1 : ℝ) = 40 by norm_num [s4]]; exact r3) hX
      (by unfold thetaAt; rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]) (by unfold omegaAt; rw [ite_eq_right (by linarith)])
  rcases le_or_gt l (114 / 100) with e5 | e5
  · exact sep_of_block s5 ok_s5 (111/200) (8/5) rfl
      (by rw [show (s5.l0 : ℝ) = 96 / 100 by norm_num [s5]]; linarith)
      (by rw [show (s5.l1 : ℝ) = 114 / 100 by norm_num [s5]]; linarith)
      (by
        refine ⟨?_, ?_, ?_, r5⟩
        · rw [show (s5.R.w0 : ℝ) = 3 by norm_num [s5]]; exact r1
        · rw [show (s5.R.v0 : ℝ) = 0 by norm_num [s5]]; exact (mul_nonneg (mul_nonneg (q_pos hl).le (by linarith [q_lt_one hl])) hX)
        · rw [show (s5.R.v1 : ℝ) = 40 by norm_num [s5]]; exact r3) hX
      (by unfold thetaAt; rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]) (by unfold omegaAt; rw [ite_eq_right (by linarith)])
  rcases le_or_gt l (121 / 100) with e6 | e6
  · exact sep_of_block s6 ok_s6 (111/200) (8/5) rfl
      (by rw [show (s6.l0 : ℝ) = 114 / 100 by norm_num [s6]]; linarith)
      (by rw [show (s6.l1 : ℝ) = 121 / 100 by norm_num [s6]]; linarith)
      (by
        refine ⟨?_, ?_, ?_, r5⟩
        · rw [show (s6.R.w0 : ℝ) = 3 by norm_num [s6]]; exact r1
        · rw [show (s6.R.v0 : ℝ) = 0 by norm_num [s6]]; exact (mul_nonneg (mul_nonneg (q_pos hl).le (by linarith [q_lt_one hl])) hX)
        · rw [show (s6.R.v1 : ℝ) = 40 by norm_num [s6]]; exact r3) hX
      (by unfold thetaAt; rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]) (by unfold omegaAt; rw [ite_eq_right (by linarith)])
  have e9 : 251 / 100 ≤ l := hout.resolve_left (not_lt.2 e6.le)
  exact sep_of_block s9 ok_s9 (111/200) (8/5) rfl
    (by rw [show (s9.l0 : ℝ) = 251 / 100 by norm_num [s9]]; exact e9)
    (by rw [show (s9.l1 : ℝ) = 268 / 100 by norm_num [s9]]; exact top)
    (by
      refine ⟨?_, ?_, ?_, r5⟩
      · rw [show (s9.R.w0 : ℝ) = 3 by norm_num [s9]]; exact r1
      · rw [show (s9.R.v0 : ℝ) = 0 by norm_num [s9]]; exact (mul_nonneg (mul_nonneg (q_pos hl).le (by linarith [q_lt_one hl])) hX)
      · rw [show (s9.R.v1 : ℝ) = 40 by norm_num [s9]]; exact r3) hX
    (by unfold thetaAt; rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]) (by unfold omegaAt; rw [ite_eq_right (by linarith)])

/-- A block with the joint budget: a row of it at a point of its range and region. -/
lemma joint_of_block (b : Block) (ok : b.ok = true) (hb : ∀ r ∈ b.rows, r.b = 0) (hB : b.B = joint)
    {l X : ℝ} (lo : (b.l0 : ℝ) ≤ l) (hi : l ≤ b.l1) (Rg : Reg b.R l X) (hX : 0 ≤ X) :
    ∃ r : Row, 0 ≤ r.v ∧ 0 ≤ r.J ∧ r.b = 0 ∧ ∀ (m : ℕ) (d : ℤ), H joint r l X < G joint r (qq l) m d := by
  obtain ⟨r, hr, v, j, -, h⟩ := row_at_of_block b ok lo hi Rg hX
  exact ⟨r, v, j, hb r hr, by rw [← hB]; exact h⟩

/-- **7.4 (rows with the joint budget)**: for `121/100 ≤ λ < 251/100`, at every point of the region some row satisfies
the hypothesis of the row lemma 7.1 with the joint budget (M). -/
theorem joint_rows_at {l X : ℝ} (h0 : 121 / 100 ≤ l) (h1 : l < 251 / 100) (hX : 0 ≤ X) (R : Dom l X) :
    ∃ r : Row, 0 ≤ r.v ∧ 0 ≤ r.J ∧ r.b = 0 ∧ ∀ (m : ℕ) (d : ℤ), H joint r l X < G joint r (qq l) m d := by
  have hl : 0 < l := by linarith
  obtain ⟨r1, -, r3, r5⟩ := R
  have V0 : 0 ≤ qq l * (1 - qq l) * X := mul_nonneg (mul_nonneg (q_pos hl).le (by linarith [q_lt_one hl])) hX
  rcases le_or_gt (23 / 10) l with c | c
  · exact joint_of_block k2 ok_k2 (by decide +kernel) rfl
      (by rw [show (k2.l0 : ℝ) = 230 / 100 by norm_num [k2]]; linarith)
      (by rw [show (k2.l1 : ℝ) = 251 / 100 by norm_num [k2]]; exact h1.le)
      ⟨by simpa [k2] using r1, by simpa [k2] using V0, by simpa [k2] using r3, r5⟩ hX
  rcases le_or_gt 6 (qq l * (1 - qq l) * X) with v | v
  · rcases le_or_gt l 2 with e | e
    · exact joint_of_block k0 ok_k0 (by decide +kernel) rfl
        (by rw [show (k0.l0 : ℝ) = 121 / 100 by norm_num [k0]]; exact h0)
        (by rw [show (k0.l1 : ℝ) = 2 by norm_num [k0]]; exact e)
        ⟨by simpa [k0] using r1, by simpa [k0] using v, by simpa [k0] using r3, r5⟩ hX
    · exact joint_of_block k1 ok_k1 (by decide +kernel) rfl
        (by rw [show (k1.l0 : ℝ) = 2 by norm_num [k1]]; exact e.le)
        (by rw [show (k1.l1 : ℝ) = 230 / 100 by norm_num [k1]]; linarith)
        ⟨by simpa [k1] using r1, by simpa [k1] using v, by simpa [k1] using r3, r5⟩ hX
  rcases le_or_gt l (131 / 100) with e0 | e0
  · exact joint_of_block j0 ok_j0 (by decide +kernel) rfl
      (by rw [show (j0.l0 : ℝ) = 121 / 100 by norm_num [j0]]; linarith)
      (by rw [show (j0.l1 : ℝ) = 131 / 100 by norm_num [j0]]; linarith)
      ⟨by simpa [j0] using r1, by simpa [j0] using V0, by simpa [j0] using v, r5⟩ hX
  rcases le_or_gt l (141 / 100) with e1 | e1
  · exact joint_of_block j1 ok_j1 (by decide +kernel) rfl
      (by rw [show (j1.l0 : ℝ) = 131 / 100 by norm_num [j1]]; linarith)
      (by rw [show (j1.l1 : ℝ) = 141 / 100 by norm_num [j1]]; linarith)
      ⟨by simpa [j1] using r1, by simpa [j1] using V0, by simpa [j1] using v, r5⟩ hX
  rcases le_or_gt l (151 / 100) with e2 | e2
  · exact joint_of_block j2 ok_j2 (by decide +kernel) rfl
      (by rw [show (j2.l0 : ℝ) = 141 / 100 by norm_num [j2]]; linarith)
      (by rw [show (j2.l1 : ℝ) = 151 / 100 by norm_num [j2]]; linarith)
      ⟨by simpa [j2] using r1, by simpa [j2] using V0, by simpa [j2] using v, r5⟩ hX
  rcases le_or_gt l (161 / 100) with e3 | e3
  · exact joint_of_block j3 ok_j3 (by decide +kernel) rfl
      (by rw [show (j3.l0 : ℝ) = 151 / 100 by norm_num [j3]]; linarith)
      (by rw [show (j3.l1 : ℝ) = 161 / 100 by norm_num [j3]]; linarith)
      ⟨by simpa [j3] using r1, by simpa [j3] using V0, by simpa [j3] using v, r5⟩ hX
  rcases le_or_gt l (17 / 10) with e4 | e4
  · exact joint_of_block j4 ok_j4 (by decide +kernel) rfl
      (by rw [show (j4.l0 : ℝ) = 161 / 100 by norm_num [j4]]; linarith)
      (by rw [show (j4.l1 : ℝ) = 17 / 10 by norm_num [j4]]; linarith)
      ⟨by simpa [j4] using r1, by simpa [j4] using V0, by simpa [j4] using v, r5⟩ hX
  rcases le_or_gt l (18 / 10) with e5 | e5
  · exact joint_of_block j5 ok_j5 (by decide +kernel) rfl
      (by rw [show (j5.l0 : ℝ) = 17 / 10 by norm_num [j5]]; linarith)
      (by rw [show (j5.l1 : ℝ) = 18 / 10 by norm_num [j5]]; linarith)
      ⟨by simpa [j5] using r1, by simpa [j5] using V0, by simpa [j5] using v, r5⟩ hX
  rcases le_or_gt l (19 / 10) with e6 | e6
  · exact joint_of_block j6 ok_j6 (by decide +kernel) rfl
      (by rw [show (j6.l0 : ℝ) = 18 / 10 by norm_num [j6]]; linarith)
      (by rw [show (j6.l1 : ℝ) = 19 / 10 by norm_num [j6]]; linarith)
      ⟨by simpa [j6] using r1, by simpa [j6] using V0, by simpa [j6] using v, r5⟩ hX
  rcases le_or_gt l (195 / 100) with e7 | e7
  · exact joint_of_block j7 ok_j7 (by decide +kernel) rfl
      (by rw [show (j7.l0 : ℝ) = 19 / 10 by norm_num [j7]]; linarith)
      (by rw [show (j7.l1 : ℝ) = 195 / 100 by norm_num [j7]]; linarith)
      ⟨by simpa [j7] using r1, by simpa [j7] using V0, by simpa [j7] using v, r5⟩ hX
  rcases le_or_gt l (2) with e8 | e8
  · exact joint_of_block j8 ok_j8 (by decide +kernel) rfl
      (by rw [show (j8.l0 : ℝ) = 195 / 100 by norm_num [j8]]; linarith)
      (by rw [show (j8.l1 : ℝ) = 2 by norm_num [j8]]; linarith)
      ⟨by simpa [j8] using r1, by simpa [j8] using V0, by simpa [j8] using v, r5⟩ hX
  rcases le_or_gt l (21 / 10) with e9 | e9
  · exact joint_of_block j9 ok_j9 (by decide +kernel) rfl
      (by rw [show (j9.l0 : ℝ) = 2 by norm_num [j9]]; linarith)
      (by rw [show (j9.l1 : ℝ) = 21 / 10 by norm_num [j9]]; linarith)
      ⟨by simpa [j9] using r1, by simpa [j9] using V0, by simpa [j9] using v, r5⟩ hX
  exact joint_of_block j10 ok_j10 (by decide +kernel) rfl
    (by rw [show (j10.l0 : ℝ) = 21 / 10 by norm_num [j10]]; linarith)
    (by rw [show (j10.l1 : ℝ) = 23 / 10 by norm_num [j10]]; linarith)
    ⟨by simpa [j10] using r1, by simpa [j10] using V0, by simpa [j10] using v, r5⟩ hX

end FPL.Rows.High

#print axioms FPL.Rows.High.row_count
#print axioms FPL.Rows.High.sep_rows_at
#print axioms FPL.Rows.High.joint_rows_at
