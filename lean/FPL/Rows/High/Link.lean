import FPL.Rows.High.Check
import FPL.Rows.Low.Cover

/-! Rectangles enclosing the curved boundary. S is claimed, not established. -/
namespace FPL.Rows.High

def fits (b : Block) : Prop :=
  0 < b.l0 ∧ b.l1 ≤ 1/4 ∧ b.R.v0 = 0 ∧ b.R.v1 = 40 ∧
  Low.startOK (qa b.l1) (b.R.w0 / qa b.l1) = true ∧
  0 ≤ b.R.w0 ∧
  1 / (1 + 2*b.l0) + b.l0 / 2 ≤ b.B.β ∧
  1/400 ≤ (b.B.β - (1 / (1 + 2*b.l0) + b.l0 / 2)) * (1 - qa b.l1) * b.R.w0

instance (b : Block) : Decidable (fits b) := by unfold fits; infer_instance

lemma theta_decr {a l : ℝ} (ha : 0 < a) (h : a ≤ l) (hl : l ≤ 1/4) :
    1/(1+2*l) + l/2 ≤ 1/(1+2*a) + a/2 := by
  have h1 : 0 < l := lt_of_lt_of_le ha h
  have h2 : (1+2*l)*(1+2*a) ≤ 4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h)]
  have m := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h2)
  field_simp
  linarith

/-- Lower activity row with a uniform buffer over the actual budget. -/
def Buffered (l X : ℝ) : Prop :=
  ∃ (T : ℚ) (r : Row), 0 ≤ r.v ∧ 0 ≤ r.J ∧ 0 ≤ r.b ∧
    1/(1+2*l) + l/2 ≤ T ∧
    1/400 ≤ ((T : ℝ) - (1/(1+2*l) + l/2)) * (qq l * (1-qq l) * X) ∧
    ∀ m d, H (sep T 1) r l X < G (sep T 1) r (qq l) m d

lemma buffer_of_block (b : Block) (ok : b.ok = true) (h5 : b.B = sep b.B.β 1) (fit : fits b)
    {l X : ℝ} (lo : (b.l0 : ℝ) ≤ l) (hi : l ≤ b.l1) (hX : 0 ≤ X)
    (hw : 1 ≤ 2 * qq l * X)
    (hs : 1 < qq l * (Real.sqrt (2 * qq l * X) + 3 / 2 + 1 / Real.sqrt (2 * qq l * X)))
    (hv : qq l * (1-qq l) * X < 40) : Buffered l X := by
  obtain ⟨h0,h1,h2,h3,h4,w0,h6,h7⟩ := fit
  have hp : (0 : ℝ) < b.l0 := by exact_mod_cast h0
  have hl : 0 < l := hp.trans_le lo
  have hr := (Rat.cast_le (K := ℝ)).2 h1
  push_cast at hr
  have q0 := q_pos hl
  have qb : qq l ≤ (qa b.l1 : ℝ) := by rw [qa_cast]; exact qq_mono hl.le hi
  have bp := q0.trans_le qb
  have b1 : (qa b.l1 : ℝ) < 1 := by rw [qa_cast]; exact q_lt_one (hl.trans_le hi)
  have W : (b.R.w0 : ℝ) ≤ qq l * X := by
    have eq : 2 * (qa b.l1 : ℝ) * (qq l * X / qa b.l1) = 2 * qq l * X := by field_simp
    have m := Low.startOK_sound (X := qq l * X / qa b.l1) h4 bp le_rfl
      (by rw [eq]; exact hw)
      (by rw [eq]; exact hs.trans_le (mul_le_mul_of_nonneg_right qb (by positivity)))
    rw [Rat.cast_div] at m
    exact (div_le_div_iff_of_pos_right bp).mp m
  have reg : Reg b.R l X := by
    rw [Reg, h2, h3, Rat.cast_zero, Rat.cast_ofNat]
    exact ⟨W, by have := q_lt_one hl; exact mul_nonneg (mul_nonneg q0.le (by linarith)) hX,
      hv, fun _ => by linarith⟩
  obtain ⟨r, -, rv, rj, rb, H0⟩ := row_at_of_block b ok lo hi reg hX
  rw [h5] at H0
  have c := (Rat.cast_le (K := ℝ)).2 h6
  have d := (Rat.cast_le (K := ℝ)).2 h7
  push_cast at c d
  have dec := theta_decr hp lo (hi.trans hr)
  refine ⟨b.B.β,r,rv,rj,rb,dec.trans c,d.trans ?_,H0⟩
  have z : 0 ≤ qq l * X := mul_nonneg q0.le hX
  rw [show qq l * (1-qq l) * X = (1-qq l) * (qq l * X) by ring, ← mul_assoc]
  exact mul_le_mul (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)) W
    (by exact_mod_cast w0)
    (mul_nonneg (by linarith) (by linarith))

end FPL.Rows.High
