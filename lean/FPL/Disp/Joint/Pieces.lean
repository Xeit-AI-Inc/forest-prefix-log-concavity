import FPL.Disp.Joint.Gen

/-!
# 5.6(a): a whole piece of activities

`theta_piece` and `omega_piece`: if the Boolean certificates of the conditions are `true`, then `θ ≤ a` (resp.
`ω ≤ b`) for every forest, every heaviest independent set and every `λ` of the closed piece.

S is claimed, not established.
-/

open Finset

noncomputable section

namespace FPL.Disp.Joint

open FPL FPL.Disp.Joint.Data FPL.Disp.Poly

def one5 : Atoms := ⟨Ex.q 1 1, Ex.q 1 1, Ex.q 1 1, Ex.q 1 1, Ex.q 1 1⟩

/-- The data function as a polynomial in `v0 = s` and `v2 = y/q`. -/
def sideQ (c : Tbl) : Q :=
  tQ one5 c ⟨Ex.q 2 1 * Ex.v0 - Ex.q 1 1, {}⟩ ⟨Ex.q 2 1 * Ex.v2 - Ex.q 1 1, {}⟩

/-- The same at `y = 0`. -/
def atZero (c : Tbl) : Q := tQ one5 c ⟨Ex.q 2 1 * Ex.v0 - Ex.q 1 1, {}⟩ (qc (-1) 1)

/-- `4 α(0) H(0) - g(0)²`. -/
def rootQ (am gm hm : Tbl) : Q :=
  qsub one5 (qmul (qc 4 1) (qmul (atZero am) (atZero hm))) (qmul (atZero gm) (atZero gm))

/-- The piece is well formed. -/
structure Par.Ok (P : Par) : Prop where
  D_pos : 0 < P.D
  dN_pos : 0 < P.dN
  lo_pos : 0 < P.loN

lemma pos_one5 (v : ℕ → ℝ) : Pos one5 v := by
  constructor <;> simp [one5]

def sv (P : Par) (l τ : ℝ) : ℕ → ℝ := fun i =>
  if i = 0 then (l - lam0 P) / (lam1 P - lam0 P) else if i = 2 then τ else 0

structure InPiece (P : Par) (l : ℝ) : Prop where
  lo : lam0 P ≤ l
  hi : l ≤ lam1 P

lemma l_pos {P : Par} (ok : P.Ok) {l : ℝ} (h : InPiece P l) : 0 < l := by
  have : 0 < lam0 P := div_pos (by exact_mod_cast ok.lo_pos) (by exact_mod_cast ok.D_pos)
  linarith [h.lo]

lemma piece_len {P : Par} (ok : P.Ok) : 0 < lam1 P - lam0 P := by
  have : lam1 P - lam0 P = (P.dN:ℝ) / P.D := by unfold lam1 lam0; ring
  rw [this]; exact div_pos (by exact_mod_cast ok.dN_pos) (by exact_mod_cast ok.D_pos)

lemma sv_cube {P : Par} (ok : P.Ok) {l τ : ℝ} (h : InPiece P l) (t0 : 0 ≤ τ) (t1 : τ ≤ 1) :
    ∀ i, 0 ≤ sv P l τ i ∧ sv P l τ i ≤ 1 := by
  intro i
  have d := piece_len ok
  unfold sv
  split
  · exact ⟨div_nonneg (by linarith [h.lo]) d.le, (div_le_one d).2 (by linarith [h.hi])⟩
  split
  · exact ⟨t0, t1⟩
  · simp

lemma val_wv {P : Par} (l τ : ℝ) : val one5 (sv P l τ) ⟨Ex.q 2 1 * Ex.v0 - Ex.q 1 1, {}⟩
    = 2 * ((l - lam0 P) / (lam1 P - lam0 P)) - 1 := by
  rw [val_ex]; simp [sv]

lemma side_sound {P : Par} (ok : P.Ok) {c : Tbl} {T : Tree} (hc : okQ T (sideQ c) = true) {l : ℝ}
    (h : InPiece P l) : ∀ y, 0 ≤ y → y ≤ qq l → 0 ≤ fn P c l y := by
  intro y y0 y1
  have hl := l_pos ok h
  have q0 : 0 < qq l := by unfold qq; positivity
  have cube := sv_cube ok h (τ := y / qq l) (div_nonneg y0 q0.le) ((div_le_one q0).2 y1)
  have pos := pos_one5 (sv P l (y / qq l))
  have := okQ_sound pos hc cube
  have tv : val one5 (sv P l (y / qq l)) ⟨Ex.q 2 1 * Ex.v2 - Ex.q 1 1, {}⟩ = 2 * (y / qq l) - 1 := by
    rw [val_ex]; simp [sv]
  rw [sideQ, val_tQ pos, val_wv, tv] at this
  exact this

lemma atZero_val {P : Par} (c : Tbl) (l τ : ℝ) : val one5 (sv P l τ) (atZero c) = fn P c l 0 := by
  unfold atZero
  rw [val_tQ (pos_one5 _), val_wv, val_qc]
  unfold fn; congr 1; norm_num

lemma root_sound {P : Par} (ok : P.Ok) {am gm hm : Tbl} {T : Tree} (hc : okQ T (rootQ am gm hm) = true)
    {l : ℝ} (h : InPiece P l) : fn P gm l 0 ^ 2 ≤ 4 * (fn P am l 0 * fn P hm l 0) := by
  have cube := sv_cube ok h (τ := 0) le_rfl zero_le_one
  have pos := pos_one5 (sv P l 0)
  have := okQ_sound pos hc cube
  rw [rootQ, val_sub pos, val_mul, val_mul, val_mul, atZero_val, atZero_val, atZero_val, val_qc] at this
  norm_num at this
  nlinarith

lemma xmax_le_q {l Y : ℝ} (hl : 0 < l) : xmax l Y ≤ qq l := by
  rw [xmax_eq hl]
  have := mul_pos hl (Real.exp_pos (-Y))
  unfold qq
  exact div_le_div_of_nonneg_left hl.le (by linarith) (by linarith)

lemma mkPt {P : Par} (ok : P.Ok) {l x Y : ℝ} (h : InPiece P l) (Y0 : 0 ≤ Y) (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) :
    Pt P l x Y := ⟨ok.D_pos, ok.dN_pos, l_pos ok h, h.lo, h.hi, Y0, x0, x1⟩

/-! ## `θ ≤ a` on a piece -/

def tyS (am gm hm th : Tbl) (atP : Bool) : Typ := ⟨am, gm, hm, am, gm, hm, th, true, atP, false⟩

structure SideS (am gm hm th : Tbl) (t1 t2 t3 t4 : Tree) : Prop where
  sam : okQ t1 (sideQ am) = true
  shm : okQ t2 (sideQ hm) = true
  sth : okQ t3 (sideQ th) = true
  sroot : okQ t4 (rootQ am gm hm) = true

theorem theta_piece {P : Par} (ok : P.Ok) (lab : P.labelled = false) {am gm hm th : Tbl} {s1 s2 s3 s4 : Tree}
    (side : SideS am gm hm th s1 s2 s3 s4)
    {tl1 tl2 : Tl} {iv1 iv2 : List Iv}
    (c1 : checkAll P (tyS am gm hm th true) tl1 iv1 = true)
    (c2 : checkAll P (tyS am gm hm th false) tl2 iv2 = true)
    {l : ℝ} (h : InPiece P l) {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.IsAcyclic)
    (hn : 0 < Fintype.card V) (A : Finset V) (hA : Heaviest G l A) :
    theta G l A ≤ (P.aN:ℝ) / P.D := by
  have hl := l_pos ok h
  refine theta_le (g0 := fn P am l) (g := fn P gm l) (H := fn P hm l) (θ := fn P th l) hl ?_ G hG hn A hA
  have Hnn := side_sound ok side.shm h
  have Ann := side_sound ok side.sam h
  have q0 : 0 ≤ qq l := by unfold qq; positivity
  refine ⟨Hnn, side_sound ok side.sth h, fun Y z Y0 => ?_, fun Y x w m Y0 hw x0 x1 hm' => ?_⟩
  · have a0 := Ann 0 le_rfl q0
    have h0 := Hnn 0 le_rfl q0
    have d := root_sound ok side.sroot h
    have ρ0 : 0 < rhoY l Y := mul_pos hl (Real.exp_pos _)
    have η0 : 0 < etaY l Y := Real.log_pos (by linarith)
    unfold FPL.Disp.msg
    set η := etaY l Y
    set u := rY l Y * z
    have key : 0 ≤ fn P am l 0 * η ^ 2 + fn P gm l 0 * η * u + fn P hm l 0 * u ^ 2 := by
      rcases h0.eq_or_lt with e | e
      · have g0 : fn P gm l 0 = 0 := by
          have : fn P gm l 0 ^ 2 ≤ 0 := by rw [← e] at d; simpa using d
          exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
        rw [g0, ← e]; simp only [zero_mul, add_zero]; exact mul_nonneg a0 (sq_nonneg _)
      · have i : 4 * fn P hm l 0 * (fn P am l 0 * η ^ 2 + fn P gm l 0 * η * u + fn P hm l 0 * u ^ 2)
            = (2 * fn P hm l 0 * u + fn P gm l 0 * η) ^ 2
              + (4 * (fn P am l 0 * fn P hm l 0) - fn P gm l 0 ^ 2) * η ^ 2 := by ring
        have : 0 ≤ 4 * fn P hm l 0 * (fn P am l 0 * η ^ 2 + fn P gm l 0 * η * u + fn P hm l 0 * u ^ 2) := by
          rw [i]; exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
        exact nonneg_of_mul_nonneg_right this (by linarith)
    have e : fn P am l 0 * η + fn P gm l 0 * u + fn P hm l 0 * (u ^ 2 / η)
        = (fn P am l 0 * η ^ 2 + fn P gm l 0 * η * u + fn P hm l 0 * u ^ 2) / η := by field_simp
    rw [e]; exact div_nonneg key η0.le
  · have pt := mkPt ok h Y0 x0 x1
    have xq : x ≤ qq l := x1.trans (xmax_le_q hl)
    have pr := pY_range hl Y0 x0 x1
    have K : Kf P l = (1 + (P.aN:ℝ) / P.D) / (1 + l) := by simp [Kf, lab]
    have S : ∀ atP, Signs P (tyS am gm hm th atP) l x Y := fun _ =>
      ⟨Ann x x0 xq, Hnn x x0 xq, Ann _ pr.1 pr.2⟩
    rcases hm' with e | e
    · have g := goal_of_all c1 pt (fun k => by cases k) (S true) w hw
      simp only [tyS, cr, ite_true] at g
      rw [e]; exact g
    · have g := goal_of_all c2 pt (fun k => by cases k) (S false) w hw
      simp only [tyS, cr, ite_true, ite_false, Bool.false_eq_true, K] at g
      rw [e]; exact g

/-! ## `ω ≤ b` on a piece -/

structure Msg3 where
  a : Tbl
  g : Tbl
  h : Tbl

def nil3 : Msg3 := ⟨[], [], []⟩

def tyA (msg price : Msg3) (th : Tbl) (c atP root : Bool) : Typ :=
  ⟨msg.a, msg.g, msg.h, price.a, price.g, price.h, th, c, atP, root⟩

structure SideA (d0 d1 : Msg3) (th1 : Tbl) (t1 t2 t3 t4 t5 : Tree) : Prop where
  a0 : okQ t1 (sideQ d0.a) = true
  a1 : okQ t2 (sideQ d1.a) = true
  h0 : okQ t3 (sideQ d0.h) = true
  h1 : okQ t4 (sideQ d1.h) = true
  th1 : okQ t5 (sideQ th1) = true

lemma fn_nil (P : Par) (l y : ℝ) : fn P [] l y = 0 := by simp [fn, tval, hR]

def mkData (P : Par) (l : ℝ) (d0 d1 : Msg3) (th0 th1 : Tbl) : Data where
  g0 L y := fn P (if L then d0.a else d1.a) l y
  g L y := fn P (if L then d0.g else d1.g) l y
  H L y := fn P (if L then d0.h else d1.h) l y
  θA y := fn P th0 l y
  θN y := fn P th1 l y

theorem omega_piece {P : Par} (ok : P.Ok) (lab : P.labelled = true) (a_nonneg : 0 ≤ P.aN) {d0 d1 : Msg3}
    {th0 th1 : Tbl} {s1 s2 s3 s4 s5 : Tree} (side : SideA d0 d1 th1 s1 s2 s3 s4 s5)
    {tl1 tl2 tl3 tl4 tl5 tl6 : Tl} {iv1 iv2 iv3 iv4 iv5 iv6 : List Iv}
    (c1 : checkAll P (tyA d1 d0 th0 true true false) tl1 iv1 = true)
    (c2 : checkAll P (tyA d1 d0 th1 true false false) tl2 iv2 = true)
    (c3 : checkAll P (tyA d1 d1 th1 false true false) tl3 iv3 = true)
    (c4 : checkAll P (tyA nil3 d1 th1 false true true) tl4 iv4 = true)
    (c5 : checkAll P (tyA d0 d1 th0 false false false) tl5 iv5 = true)
    (c6 : checkAll P (tyA d0 d1 th1 false true false) tl6 iv6 = true)
    {l : ℝ} (h : InPiece P l) {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.IsAcyclic)
    (hn : 0 < Fintype.card V) (A : Finset V) (hA : Heaviest G l A) :
    omega G l A ≤ (P.aN:ℝ) / P.D := by
  have hl := l_pos ok h
  have D0 : (0:ℝ) < P.D := by exact_mod_cast ok.D_pos
  have b0 : (0:ℝ) ≤ (P.aN:ℝ) / P.D := div_nonneg (by exact_mod_cast a_nonneg) D0.le
  have K : Kf P l = (1 + (P.aN:ℝ) / P.D * l) / (1 + l) := by simp [Kf, lab]
  have A0 := side_sound ok side.a0 h
  have A1 := side_sound ok side.a1 h
  have H0 := side_sound ok side.h0 h
  have H1 := side_sound ok side.h1 h
  set D := mkData P l d0 d1 th0 th1 with Ddef
  refine omega_le (D := D) hl ?_ ?_ ?_ ?_ G hG hn A hA
  · refine ⟨?_, ?_, side_sound ok side.th1 h, ?_⟩
    · have : 0 ≤ (P.aN:ℝ) / P.D * l := mul_nonneg b0 hl.le
      exact div_pos (by linarith) (by linarith)
    · intro L y y0 y1
      cases L
      · exact H1 y y0 y1
      · exact H0 y y0 y1
    · have e : (1 - qq l) * (1:ℝ) ^ 2 = 1 / (1 + l) := by
        unfold qq; field_simp; ring
      rw [e]
      have : 0 ≤ (P.aN:ℝ) / P.D * l := mul_nonneg b0 hl.le
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  · intro Y x w Y0 hw x0 x1 m hm'
    have pt := mkPt ok h Y0 x0 x1
    have xq : x ≤ qq l := x1.trans (xmax_le_q hl)
    have pr := pY_range hl Y0 x0 x1
    rcases hm' with e | e
    · have g := goal_of_all c1 pt (fun k => by cases k)
        ⟨A1 x x0 xq, H1 x x0 xq, A0 _ pr.1 pr.2⟩ w hw
      simp only [tyA, cr, ite_true] at g
      rw [e]; exact g
    · have g := goal_of_all c2 pt (fun k => by cases k)
        ⟨A1 x x0 xq, H1 x x0 xq, A0 _ pr.1 pr.2⟩ w hw
      simp only [tyA, cr, ite_true, ite_false, Bool.false_eq_true, K] at g
      rw [e]; exact g
  · intro Y x w Y0 hw x0 x1
    have pt := mkPt ok h Y0 x0 x1
    have xq : x ≤ qq l := x1.trans (xmax_le_q hl)
    have pr := pY_range hl Y0 x0 x1
    constructor
    · have g := goal_of_all c3 pt (fun k => by cases k)
        ⟨A1 x x0 xq, H1 x x0 xq, A1 _ pr.1 pr.2⟩ w hw
      simp only [tyA, cr, ite_true, ite_false, Bool.false_eq_true] at g
      exact g
    · intro x00
      have g := goal_of_all c4 pt (fun _ => x00)
        ⟨by rw [tyA, nil3, fn_nil], by rw [tyA, nil3, fn_nil], A1 _ pr.1 pr.2⟩ w hw
      simp only [tyA, nil3, cr, fn_nil, zero_mul, add_zero, zero_add, ite_true, ite_false,
        Bool.false_eq_true] at g
      exact g
  · intro Y x w Y0 hw x0 x1 gg hg
    have pt := mkPt ok h Y0 x0 x1
    have xq : x ≤ qq l := x1.trans (xmax_le_q hl)
    have pr := pY_range hl Y0 x0 x1
    rcases hg with e | e
    · have g := goal_of_all c5 pt (fun k => by cases k)
        ⟨A0 x x0 xq, H0 x x0 xq, A1 _ pr.1 pr.2⟩ w hw
      simp only [tyA, cr, ite_false, Bool.false_eq_true, K] at g
      rw [e]; simp only [sub_zero, mul_zero, add_zero]; exact g
    · have g := goal_of_all c6 pt (fun k => by cases k)
        ⟨A0 x x0 xq, H0 x x0 xq, A1 _ pr.1 pr.2⟩ w hw
      simp only [tyA, cr, ite_true, ite_false, Bool.false_eq_true] at g
      rw [e]; simp only [sub_self, mul_zero, zero_add]; exact g

end FPL.Disp.Joint

#print axioms FPL.Disp.Joint.theta_piece
#print axioms FPL.Disp.Joint.omega_piece
