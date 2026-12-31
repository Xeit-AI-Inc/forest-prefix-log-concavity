import FPL.Disp.Mixed.Data

/-!
# 5.6(b) (computation) on [1.61, 2.51], part 020

Kernel checks of cells of the certificate of `FPL/Disp/Mixed/Window.lean`: on each cell four polynomials are positive.

S is claimed, not established.
-/

namespace FPL.Disp.Mixed.Window
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
def I_b30_40 : Iv := ⟨(11/32), (23/64), (53539/100000), (28851/50000), (13911/25000), (21357/20000), (5117/5000), (13067/12500), (45/128)⟩
theorem ok_b30_40 : okI P11 I_b30_40 = true := by decide +kernel
theorem w0_b30_40 : (iP1 P11 I_b30_40 T_b30).wf = true := by decide +kernel
theorem k0_b30_40 : check (.cut 2 .leaf .leaf) (iP1 P11 I_b30_40 T_b30) = true := by decide +kernel
theorem w1_b30_40 : (iP2 P11 I_b30_40 T_b30).wf = true := by decide +kernel
theorem k1_b30_40 : check (.cut 2 .leaf .leaf) (iP2 P11 I_b30_40 T_b30) = true := by decide +kernel
theorem w2_b30_40 : (iP3 P11 I_b30_40 T_b30).wf = true := by decide +kernel
theorem k2_b30_40 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P11 I_b30_40 T_b30) = true := by decide +kernel
theorem w3_b30_40 : (iP4 P11 I_b30_40 T_b30).wf = true := by decide +kernel
theorem k3_b30_40 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P11 I_b30_40 T_b30) = true := by decide +kernel
theorem bx_b30_40 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_40.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_40.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_40 w0_b30_40 w1_b30_40 w2_b30_40 w3_b30_40 k0_b30_40 k1_b30_40 k2_b30_40 k3_b30_40 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_41 : Iv := ⟨(23/64), (3/8), (27703/50000), (59591/100000), (57521/100000), (5117/5000), (24521/25000), (25047/25000), (47/128)⟩
theorem ok_b30_41 : okI P11 I_b30_41 = true := by decide +kernel
theorem w0_b30_41 : (iP1 P11 I_b30_41 T_b30).wf = true := by decide +kernel
theorem k0_b30_41 : check (.cut 2 .leaf .leaf) (iP1 P11 I_b30_41 T_b30) = true := by decide +kernel
theorem w1_b30_41 : (iP2 P11 I_b30_41 T_b30).wf = true := by decide +kernel
theorem k1_b30_41 : check (.cut 2 .leaf .leaf) (iP2 P11 I_b30_41 T_b30) = true := by decide +kernel
theorem w2_b30_41 : (iP3 P11 I_b30_41 T_b30).wf = true := by decide +kernel
theorem k2_b30_41 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P11 I_b30_41 T_b30) = true := by decide +kernel
theorem w3_b30_41 : (iP4 P11 I_b30_41 T_b30).wf = true := by decide +kernel
theorem k3_b30_41 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P11 I_b30_41 T_b30) = true := by decide +kernel
theorem bx_b30_41 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_41.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_41.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_41 w0_b30_41 w1_b30_41 w2_b30_41 w3_b30_41 k0_b30_41 k1_b30_41 k2_b30_41 k3_b30_41 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_42 : Iv := ⟨(11/32), (23/64), (27889/50000), (59947/100000), (28943/50000), (21357/20000), (5117/5000), (13067/12500), (45/128)⟩
theorem ok_b30_42 : okI P12 I_b30_42 = true := by decide +kernel
theorem w0_b30_42 : (iP1 P12 I_b30_42 T_b30).wf = true := by decide +kernel
theorem k0_b30_42 : check (.cut 2 .leaf .leaf) (iP1 P12 I_b30_42 T_b30) = true := by decide +kernel
theorem w1_b30_42 : (iP2 P12 I_b30_42 T_b30).wf = true := by decide +kernel
theorem k1_b30_42 : check (.cut 2 .leaf .leaf) (iP2 P12 I_b30_42 T_b30) = true := by decide +kernel
theorem w2_b30_42 : (iP3 P12 I_b30_42 T_b30).wf = true := by decide +kernel
theorem k2_b30_42 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P12 I_b30_42 T_b30) = true := by decide +kernel
theorem w3_b30_42 : (iP4 P12 I_b30_42 T_b30).wf = true := by decide +kernel
theorem k3_b30_42 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P12 I_b30_42 T_b30) = true := by decide +kernel
theorem bx_b30_42 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P12.lo:ℝ) ≤ l) (hi : l ≤ (P12.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_42.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_42.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_42 w0_b30_42 w1_b30_42 w2_b30_42 w3_b30_42 k0_b30_42 k1_b30_42 k2_b30_42 k3_b30_42 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_43 : Iv := ⟨(23/64), (3/8), (28851/50000), (61889/100000), (59819/100000), (5117/5000), (24521/25000), (25047/25000), (47/128)⟩
theorem ok_b30_43 : okI P12 I_b30_43 = true := by decide +kernel
theorem w0_b30_43 : (iP1 P12 I_b30_43 T_b30).wf = true := by decide +kernel
theorem k0_b30_43 : check (.cut 2 .leaf .leaf) (iP1 P12 I_b30_43 T_b30) = true := by decide +kernel
theorem w1_b30_43 : (iP2 P12 I_b30_43 T_b30).wf = true := by decide +kernel
theorem k1_b30_43 : check (.cut 2 .leaf .leaf) (iP2 P12 I_b30_43 T_b30) = true := by decide +kernel
theorem w2_b30_43 : (iP3 P12 I_b30_43 T_b30).wf = true := by decide +kernel
theorem k2_b30_43 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P12 I_b30_43 T_b30) = true := by decide +kernel
theorem w3_b30_43 : (iP4 P12 I_b30_43 T_b30).wf = true := by decide +kernel
theorem k3_b30_43 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P12 I_b30_43 T_b30) = true := by decide +kernel
theorem bx_b30_43 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P12.lo:ℝ) ≤ l) (hi : l ≤ (P12.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_43.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_43.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_43 w0_b30_43 w1_b30_43 w2_b30_43 w3_b30_43 k0_b30_43 k1_b30_43 k2_b30_43 k3_b30_43 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_44 : Iv := ⟨(5/16), (11/32), (26943/50000), (1944/3125), (11627/20000), (29079/25000), (21357/20000), (22287/20000), (21/64)⟩
theorem ok_b30_44 : okI P4 I_b30_44 = true := by decide +kernel
theorem w0_b30_44 : (iP1 P4 I_b30_44 T_b30).wf = true := by decide +kernel
theorem k0_b30_44 : check (.cut 2 .leaf .leaf) (iP1 P4 I_b30_44 T_b30) = true := by decide +kernel
theorem w1_b30_44 : (iP2 P4 I_b30_44 T_b30).wf = true := by decide +kernel
theorem k1_b30_44 : check (.cut 2 .leaf .leaf) (iP2 P4 I_b30_44 T_b30) = true := by decide +kernel
theorem w2_b30_44 : (iP3 P4 I_b30_44 T_b30).wf = true := by decide +kernel
theorem k2_b30_44 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P4 I_b30_44 T_b30) = true := by decide +kernel
theorem w3_b30_44 : (iP4 P4 I_b30_44 T_b30).wf = true := by decide +kernel
theorem k3_b30_44 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P4 I_b30_44 T_b30) = true := by decide +kernel
theorem bx_b30_44 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_44.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_44.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_44 w0_b30_44 w1_b30_44 w2_b30_44 w3_b30_44 k0_b30_44 k1_b30_44 k2_b30_44 k3_b30_44 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_45 : Iv := ⟨(11/32), (23/64), (57967/100000), (62143/100000), (30039/50000), (21357/20000), (5117/5000), (13067/12500), (45/128)⟩
theorem ok_b30_45 : okI P13 I_b30_45 = true := by decide +kernel
theorem w0_b30_45 : (iP1 P13 I_b30_45 T_b30).wf = true := by decide +kernel
theorem k0_b30_45 : check (.cut 2 .leaf .leaf) (iP1 P13 I_b30_45 T_b30) = true := by decide +kernel
theorem w1_b30_45 : (iP2 P13 I_b30_45 T_b30).wf = true := by decide +kernel
theorem k1_b30_45 : check (.cut 2 .leaf .leaf) (iP2 P13 I_b30_45 T_b30) = true := by decide +kernel
theorem w2_b30_45 : (iP3 P13 I_b30_45 T_b30).wf = true := by decide +kernel
theorem k2_b30_45 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P13 I_b30_45 T_b30) = true := by decide +kernel
theorem w3_b30_45 : (iP4 P13 I_b30_45 T_b30).wf = true := by decide +kernel
theorem k3_b30_45 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P13 I_b30_45 T_b30) = true := by decide +kernel
theorem bx_b30_45 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P13.lo:ℝ) ≤ l) (hi : l ≤ (P13.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_45.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_45.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_45 w0_b30_45 w1_b30_45 w2_b30_45 w3_b30_45 k0_b30_45 k1_b30_45 k2_b30_45 k3_b30_45 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_46 : Iv := ⟨(23/64), (3/8), (59947/100000), (12827/20000), (12413/20000), (5117/5000), (24521/25000), (25047/25000), (47/128)⟩
theorem ok_b30_46 : okI P13 I_b30_46 = true := by decide +kernel
theorem w0_b30_46 : (iP1 P13 I_b30_46 T_b30).wf = true := by decide +kernel
theorem k0_b30_46 : check (.cut 2 .leaf .leaf) (iP1 P13 I_b30_46 T_b30) = true := by decide +kernel
theorem w1_b30_46 : (iP2 P13 I_b30_46 T_b30).wf = true := by decide +kernel
theorem k1_b30_46 : check (.cut 2 .leaf .leaf) (iP2 P13 I_b30_46 T_b30) = true := by decide +kernel
theorem w2_b30_46 : (iP3 P13 I_b30_46 T_b30).wf = true := by decide +kernel
theorem k2_b30_46 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P13 I_b30_46 T_b30) = true := by decide +kernel
theorem w3_b30_46 : (iP4 P13 I_b30_46 T_b30).wf = true := by decide +kernel
theorem k3_b30_46 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P13 I_b30_46 T_b30) = true := by decide +kernel
theorem bx_b30_46 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P13.lo:ℝ) ≤ l) (hi : l ≤ (P13.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_46.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_46.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_46 w0_b30_46 w1_b30_46 w2_b30_46 w3_b30_46 k0_b30_46 k1_b30_46 k2_b30_46 k3_b30_46 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_47 : Iv := ⟨(11/32), (3/8), (6011/10000), (66333/100000), (63271/100000), (21357/20000), (24521/25000), (51169/50000), (23/64)⟩
theorem ok_b30_47 : okI P14 I_b30_47 = true := by decide +kernel
theorem w0_b30_47 : (iP1 P14 I_b30_47 T_b30).wf = true := by decide +kernel
theorem k0_b30_47 : check (.cut 2 .leaf .leaf) (iP1 P14 I_b30_47 T_b30) = true := by decide +kernel
theorem w1_b30_47 : (iP2 P14 I_b30_47 T_b30).wf = true := by decide +kernel
theorem k1_b30_47 : check (.cut 2 .leaf .leaf) (iP2 P14 I_b30_47 T_b30) = true := by decide +kernel
theorem w2_b30_47 : (iP3 P14 I_b30_47 T_b30).wf = true := by decide +kernel
theorem k2_b30_47 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P14 I_b30_47 T_b30) = true := by decide +kernel
theorem w3_b30_47 : (iP4 P14 I_b30_47 T_b30).wf = true := by decide +kernel
theorem k3_b30_47 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P14 I_b30_47 T_b30) = true := by decide +kernel
theorem bx_b30_47 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P14.lo:ℝ) ≤ l) (hi : l ≤ (P14.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_47.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_47.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_47 w0_b30_47 w1_b30_47 w2_b30_47 w3_b30_47 k0_b30_47 k1_b30_47 k2_b30_47 k3_b30_47 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_48 : Iv := ⟨(3/8), (13/32), (23617/50000), (27851/50000), (51559/100000), (24521/25000), (90079/100000), (47/50), (25/64)⟩
theorem ok_b30_48 : okI P5 I_b30_48 = true := by decide +kernel
theorem w0_b30_48 : (iP1 P5 I_b30_48 T_b30).wf = true := by decide +kernel
theorem k0_b30_48 : check (.cut 2 .leaf .leaf) (iP1 P5 I_b30_48 T_b30) = true := by decide +kernel
theorem w1_b30_48 : (iP2 P5 I_b30_48 T_b30).wf = true := by decide +kernel
theorem k1_b30_48 : check .leaf (iP2 P5 I_b30_48 T_b30) = true := by decide +kernel
theorem w2_b30_48 : (iP3 P5 I_b30_48 T_b30).wf = true := by decide +kernel
theorem k2_b30_48 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P5 I_b30_48 T_b30) = true := by decide +kernel
theorem w3_b30_48 : (iP4 P5 I_b30_48 T_b30).wf = true := by decide +kernel
theorem k3_b30_48 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P5 I_b30_48 T_b30) = true := by decide +kernel
theorem bx_b30_48 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_48.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_48.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_48 w0_b30_48 w1_b30_48 w2_b30_48 w3_b30_48 k0_b30_48 k1_b30_48 k2_b30_48 k3_b30_48 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_49 : Iv := ⟨(13/32), (7/16), (50323/100000), (29467/50000), (27361/50000), (90079/100000), (82669/100000), (2697/3125), (27/64)⟩
theorem ok_b30_49 : okI P5 I_b30_49 = true := by decide +kernel
theorem w0_b30_49 : (iP1 P5 I_b30_49 T_b30).wf = true := by decide +kernel
theorem k0_b30_49 : check .leaf (iP1 P5 I_b30_49 T_b30) = true := by decide +kernel
theorem w1_b30_49 : (iP2 P5 I_b30_49 T_b30).wf = true := by decide +kernel
theorem k1_b30_49 : check .leaf (iP2 P5 I_b30_49 T_b30) = true := by decide +kernel
theorem w2_b30_49 : (iP3 P5 I_b30_49 T_b30).wf = true := by decide +kernel
theorem k2_b30_49 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P5 I_b30_49 T_b30) = true := by decide +kernel
theorem w3_b30_49 : (iP4 P5 I_b30_49 T_b30).wf = true := by decide +kernel
theorem k3_b30_49 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P5 I_b30_49 T_b30) = true := by decide +kernel
theorem bx_b30_49 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_49.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_49.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_49 w0_b30_49 w1_b30_49 w2_b30_49 w3_b30_49 k0_b30_49 k1_b30_49 k2_b30_49 k3_b30_49 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_50 : Iv := ⟨(3/8), (13/32), (52361/100000), (29143/50000), (55369/100000), (24521/25000), (90079/100000), (47/50), (25/64)⟩
theorem ok_b30_50 : okI P7 I_b30_50 = true := by decide +kernel
theorem w0_b30_50 : (iP1 P7 I_b30_50 T_b30).wf = true := by decide +kernel
theorem k0_b30_50 : check (.cut 2 .leaf .leaf) (iP1 P7 I_b30_50 T_b30) = true := by decide +kernel
theorem w1_b30_50 : (iP2 P7 I_b30_50 T_b30).wf = true := by decide +kernel
theorem k1_b30_50 : check .leaf (iP2 P7 I_b30_50 T_b30) = true := by decide +kernel
theorem w2_b30_50 : (iP3 P7 I_b30_50 T_b30).wf = true := by decide +kernel
theorem k2_b30_50 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P7 I_b30_50 T_b30) = true := by decide +kernel
theorem w3_b30_50 : (iP4 P7 I_b30_50 T_b30).wf = true := by decide +kernel
theorem k3_b30_50 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P7 I_b30_50 T_b30) = true := by decide +kernel
theorem bx_b30_50 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P7.lo:ℝ) ≤ l) (hi : l ≤ (P7.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_50.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_50.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_50 w0_b30_50 w1_b30_50 w2_b30_50 w3_b30_50 k0_b30_50 k1_b30_50 k2_b30_50 k3_b30_50 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_51 : Iv := ⟨(3/8), (25/64), (5483/10000), (29519/50000), (56957/100000), (24521/25000), (94001/100000), (4801/5000), (49/128)⟩
theorem ok_b30_51 : okI P8 I_b30_51 = true := by decide +kernel
theorem w0_b30_51 : (iP1 P8 I_b30_51 T_b30).wf = true := by decide +kernel
theorem k0_b30_51 : check (.cut 2 .leaf .leaf) (iP1 P8 I_b30_51 T_b30) = true := by decide +kernel
theorem w1_b30_51 : (iP2 P8 I_b30_51 T_b30).wf = true := by decide +kernel
theorem k1_b30_51 : check .leaf (iP2 P8 I_b30_51 T_b30) = true := by decide +kernel
theorem w2_b30_51 : (iP3 P8 I_b30_51 T_b30).wf = true := by decide +kernel
theorem k2_b30_51 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P8 I_b30_51 T_b30) = true := by decide +kernel
theorem w3_b30_51 : (iP4 P8 I_b30_51 T_b30).wf = true := by decide +kernel
theorem k3_b30_51 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P8 I_b30_51 T_b30) = true := by decide +kernel
theorem bx_b30_51 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_51.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_51.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_51 w0_b30_51 w1_b30_51 w2_b30_51 w3_b30_51 k0_b30_51 k1_b30_51 k2_b30_51 k3_b30_51 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_52 : Iv := ⟨(25/64), (13/32), (56573/100000), (30403/50000), (58713/100000), (94001/100000), (90079/100000), (4601/5000), (51/128)⟩
theorem ok_b30_52 : okI P8 I_b30_52 = true := by decide +kernel
theorem w0_b30_52 : (iP1 P8 I_b30_52 T_b30).wf = true := by decide +kernel
theorem k0_b30_52 : check (.cut 2 .leaf .leaf) (iP1 P8 I_b30_52 T_b30) = true := by decide +kernel
theorem w1_b30_52 : (iP2 P8 I_b30_52 T_b30).wf = true := by decide +kernel
theorem k1_b30_52 : check .leaf (iP2 P8 I_b30_52 T_b30) = true := by decide +kernel
theorem w2_b30_52 : (iP3 P8 I_b30_52 T_b30).wf = true := by decide +kernel
theorem k2_b30_52 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P8 I_b30_52 T_b30) = true := by decide +kernel
theorem w3_b30_52 : (iP4 P8 I_b30_52 T_b30).wf = true := by decide +kernel
theorem k3_b30_52 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P8 I_b30_52 T_b30) = true := by decide +kernel
theorem bx_b30_52 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_52.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_52.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_52 w0_b30_52 w1_b30_52 w2_b30_52 w3_b30_52 k0_b30_52 k1_b30_52 k2_b30_52 k3_b30_52 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_53 : Iv := ⟨(13/32), (7/16), (27851/50000), (15407/25000), (5871/10000), (90079/100000), (82669/100000), (2697/3125), (27/64)⟩
theorem ok_b30_53 : okI P7 I_b30_53 = true := by decide +kernel
theorem w0_b30_53 : (iP1 P7 I_b30_53 T_b30).wf = true := by decide +kernel
theorem k0_b30_53 : check .leaf (iP1 P7 I_b30_53 T_b30) = true := by decide +kernel
theorem w1_b30_53 : (iP2 P7 I_b30_53 T_b30).wf = true := by decide +kernel
theorem k1_b30_53 : check .leaf (iP2 P7 I_b30_53 T_b30) = true := by decide +kernel
theorem w2_b30_53 : (iP3 P7 I_b30_53 T_b30).wf = true := by decide +kernel
theorem k2_b30_53 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P7 I_b30_53 T_b30) = true := by decide +kernel
theorem w3_b30_53 : (iP4 P7 I_b30_53 T_b30).wf = true := by decide +kernel
theorem k3_b30_53 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P7 I_b30_53 T_b30) = true := by decide +kernel
theorem bx_b30_53 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P7.lo:ℝ) ≤ l) (hi : l ≤ (P7.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_53.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_53.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_53 w0_b30_53 w1_b30_53 w2_b30_53 w3_b30_53 k0_b30_53 k1_b30_53 k2_b30_53 k3_b30_53 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_54 : Iv := ⟨(13/32), (27/64), (29143/50000), (62543/100000), (60439/100000), (90079/100000), (17261/20000), (88173/100000), (53/128)⟩
theorem ok_b30_54 : okI P8 I_b30_54 = true := by decide +kernel
theorem w0_b30_54 : (iP1 P8 I_b30_54 T_b30).wf = true := by decide +kernel
theorem k0_b30_54 : check .leaf (iP1 P8 I_b30_54 T_b30) = true := by decide +kernel
theorem w1_b30_54 : (iP2 P8 I_b30_54 T_b30).wf = true := by decide +kernel
theorem k1_b30_54 : check .leaf (iP2 P8 I_b30_54 T_b30) = true := by decide +kernel
theorem w2_b30_54 : (iP3 P8 I_b30_54 T_b30).wf = true := by decide +kernel
theorem k2_b30_54 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P8 I_b30_54 T_b30) = true := by decide +kernel
theorem w3_b30_54 : (iP4 P8 I_b30_54 T_b30).wf = true := by decide +kernel
theorem k3_b30_54 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP4 P8 I_b30_54 T_b30) = true := by decide +kernel
theorem bx_b30_54 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_54.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_54.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_54 w0_b30_54 w1_b30_54 w2_b30_54 w3_b30_54 k0_b30_54 k1_b30_54 k2_b30_54 k3_b30_54 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_55 : Iv := ⟨(27/64), (7/16), (59971/100000), (257/400), (12427/20000), (17261/20000), (82669/100000), (84469/100000), (55/128)⟩
theorem ok_b30_55 : okI P8 I_b30_55 = true := by decide +kernel
theorem w0_b30_55 : (iP1 P8 I_b30_55 T_b30).wf = true := by decide +kernel
theorem k0_b30_55 : check .leaf (iP1 P8 I_b30_55 T_b30) = true := by decide +kernel
theorem w1_b30_55 : (iP2 P8 I_b30_55 T_b30).wf = true := by decide +kernel
theorem k1_b30_55 : check .leaf (iP2 P8 I_b30_55 T_b30) = true := by decide +kernel
theorem w2_b30_55 : (iP3 P8 I_b30_55 T_b30).wf = true := by decide +kernel
theorem k2_b30_55 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P8 I_b30_55 T_b30) = true := by decide +kernel
theorem w3_b30_55 : (iP4 P8 I_b30_55 T_b30).wf = true := by decide +kernel
theorem k3_b30_55 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P8 I_b30_55 T_b30) = true := by decide +kernel
theorem bx_b30_55 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_55.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_55.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_55 w0_b30_55 w1_b30_55 w2_b30_55 w3_b30_55 k0_b30_55 k1_b30_55 k2_b30_55 k3_b30_55 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_56 : Iv := ⟨(7/16), (15/32), (53319/100000), (12413/20000), (57789/100000), (82669/100000), (75769/100000), (39579/50000), (29/64)⟩
theorem ok_b30_56 : okI P5 I_b30_56 = true := by decide +kernel
theorem w0_b30_56 : (iP1 P5 I_b30_56 T_b30).wf = true := by decide +kernel
theorem k0_b30_56 : check .leaf (iP1 P5 I_b30_56 T_b30) = true := by decide +kernel
theorem w1_b30_56 : (iP2 P5 I_b30_56 T_b30).wf = true := by decide +kernel
theorem k1_b30_56 : check .leaf (iP2 P5 I_b30_56 T_b30) = true := by decide +kernel
theorem w2_b30_56 : (iP3 P5 I_b30_56 T_b30).wf = true := by decide +kernel
theorem k2_b30_56 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P5 I_b30_56 T_b30) = true := by decide +kernel
theorem w3_b30_56 : (iP4 P5 I_b30_56 T_b30).wf = true := by decide +kernel
theorem k3_b30_56 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P5 I_b30_56 T_b30) = true := by decide +kernel
theorem bx_b30_56 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_56.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_56.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_56 w0_b30_56 w1_b30_56 w2_b30_56 w3_b30_56 k0_b30_56 k1_b30_56 k2_b30_56 k3_b30_56 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_57 : Iv := ⟨(15/32), (1/2), (14057/25000), (32551/50000), (12153/20000), (75769/100000), (13863/20000), (72489/100000), (31/64)⟩
theorem ok_b30_57 : okI P5 I_b30_57 = true := by decide +kernel
theorem w0_b30_57 : (iP1 P5 I_b30_57 T_b30).wf = true := by decide +kernel
theorem k0_b30_57 : check .leaf (iP1 P5 I_b30_57 T_b30) = true := by decide +kernel
theorem w1_b30_57 : (iP2 P5 I_b30_57 T_b30).wf = true := by decide +kernel
theorem k1_b30_57 : check .leaf (iP2 P5 I_b30_57 T_b30) = true := by decide +kernel
theorem w2_b30_57 : (iP3 P5 I_b30_57 T_b30).wf = true := by decide +kernel
theorem k2_b30_57 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P5 I_b30_57 T_b30) = true := by decide +kernel
theorem w3_b30_57 : (iP4 P5 I_b30_57 T_b30).wf = true := by decide +kernel
theorem k3_b30_57 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P5 I_b30_57 T_b30) = true := by decide +kernel
theorem bx_b30_57 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_57.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_57.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_57 w0_b30_57 w1_b30_57 w2_b30_57 w3_b30_57 k0_b30_57 k1_b30_57 k2_b30_57 k3_b30_57 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_58 : Iv := ⟨(7/16), (15/32), (29467/50000), (3379/5000), (7919/12500), (82669/100000), (75769/100000), (39579/50000), (29/64)⟩
theorem ok_b30_58 : okI P6 I_b30_58 = true := by decide +kernel
theorem w0_b30_58 : (iP1 P6 I_b30_58 T_b30).wf = true := by decide +kernel
theorem k0_b30_58 : check .leaf (iP1 P6 I_b30_58 T_b30) = true := by decide +kernel
theorem w1_b30_58 : (iP2 P6 I_b30_58 T_b30).wf = true := by decide +kernel
theorem k1_b30_58 : check .leaf (iP2 P6 I_b30_58 T_b30) = true := by decide +kernel
theorem w2_b30_58 : (iP3 P6 I_b30_58 T_b30).wf = true := by decide +kernel
theorem k2_b30_58 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P6 I_b30_58 T_b30) = true := by decide +kernel
theorem w3_b30_58 : (iP4 P6 I_b30_58 T_b30).wf = true := by decide +kernel
theorem k3_b30_58 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P6 I_b30_58 T_b30) = true := by decide +kernel
theorem bx_b30_58 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_58.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_58.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_58 w0_b30_58 w1_b30_58 w2_b30_58 w3_b30_58 k0_b30_58 k1_b30_58 k2_b30_58 k3_b30_58 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_59 : Iv := ⟨(15/32), (1/2), (12413/20000), (70803/100000), (66531/100000), (75769/100000), (13863/20000), (72489/100000), (31/64)⟩
theorem ok_b30_59 : okI P6 I_b30_59 = true := by decide +kernel
theorem w0_b30_59 : (iP1 P6 I_b30_59 T_b30).wf = true := by decide +kernel
theorem k0_b30_59 : check .leaf (iP1 P6 I_b30_59 T_b30) = true := by decide +kernel
theorem w1_b30_59 : (iP2 P6 I_b30_59 T_b30).wf = true := by decide +kernel
theorem k1_b30_59 : check .leaf (iP2 P6 I_b30_59 T_b30) = true := by decide +kernel
theorem w2_b30_59 : (iP3 P6 I_b30_59 T_b30).wf = true := by decide +kernel
theorem k2_b30_59 : check (.cut 2 .leaf .leaf) (iP3 P6 I_b30_59 T_b30) = true := by decide +kernel
theorem w3_b30_59 : (iP4 P6 I_b30_59 T_b30).wf = true := by decide +kernel
theorem k3_b30_59 : check (.cut 2 .leaf .leaf) (iP4 P6 I_b30_59 T_b30) = true := by decide +kernel
theorem bx_b30_59 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_59.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_59.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_59 w0_b30_59 w1_b30_59 w2_b30_59 w3_b30_59 k0_b30_59 k1_b30_59 k2_b30_59 k3_b30_59 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_60 : Iv := ⟨(3/8), (25/64), (28619/50000), (15361/25000), (11873/20000), (24521/25000), (94001/100000), (4801/5000), (49/128)⟩
theorem ok_b30_60 : okI P11 I_b30_60 = true := by decide +kernel
theorem w0_b30_60 : (iP1 P11 I_b30_60 T_b30).wf = true := by decide +kernel
theorem k0_b30_60 : check (.cut 2 .leaf .leaf) (iP1 P11 I_b30_60 T_b30) = true := by decide +kernel
theorem w1_b30_60 : (iP2 P11 I_b30_60 T_b30).wf = true := by decide +kernel
theorem k1_b30_60 : check (.cut 2 .leaf .leaf) (iP2 P11 I_b30_60 T_b30) = true := by decide +kernel
theorem w2_b30_60 : (iP3 P11 I_b30_60 T_b30).wf = true := by decide +kernel
theorem k2_b30_60 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 (.cut 2 (.cut 0 .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) (iP3 P11 I_b30_60 T_b30) = true := by decide +kernel
theorem w3_b30_60 : (iP4 P11 I_b30_60 T_b30).wf = true := by decide +kernel
theorem k3_b30_60 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP4 P11 I_b30_60 T_b30) = true := by decide +kernel
theorem bx_b30_60 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_60.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_60.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_60 w0_b30_60 w1_b30_60 w2_b30_60 w3_b30_60 k0_b30_60 k1_b30_60 k2_b30_60 k3_b30_60 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_61 : Iv := ⟨(25/64), (13/32), (29519/50000), (31021/50000), (60553/100000), (94001/100000), (90079/100000), (4601/5000), (51/128)⟩
theorem ok_b30_61 : okI P17 I_b30_61 = true := by decide +kernel
theorem w0_b30_61 : (iP1 P17 I_b30_61 T_b30).wf = true := by decide +kernel
theorem k0_b30_61 : check (.cut 2 .leaf .leaf) (iP1 P17 I_b30_61 T_b30) = true := by decide +kernel
theorem w1_b30_61 : (iP2 P17 I_b30_61 T_b30).wf = true := by decide +kernel
theorem k1_b30_61 : check .leaf (iP2 P17 I_b30_61 T_b30) = true := by decide +kernel
theorem w2_b30_61 : (iP3 P17 I_b30_61 T_b30).wf = true := by decide +kernel
theorem k2_b30_61 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P17 I_b30_61 T_b30) = true := by decide +kernel
theorem w3_b30_61 : (iP4 P17 I_b30_61 T_b30).wf = true := by decide +kernel
theorem k3_b30_61 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P17 I_b30_61 T_b30) = true := by decide +kernel
theorem bx_b30_61 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P17.lo:ℝ) ≤ l) (hi : l ≤ (P17.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_61.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_61.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_61 w0_b30_61 w1_b30_61 w2_b30_61 w3_b30_61 k0_b30_61 k1_b30_61 k2_b30_61 k3_b30_61 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_62 : Iv := ⟨(25/64), (13/32), (7531/12500), (1977/3125), (61769/100000), (94001/100000), (90079/100000), (4601/5000), (51/128)⟩
theorem ok_b30_62 : okI P18 I_b30_62 = true := by decide +kernel
theorem w0_b30_62 : (iP1 P18 I_b30_62 T_b30).wf = true := by decide +kernel
theorem k0_b30_62 : check (.cut 2 .leaf .leaf) (iP1 P18 I_b30_62 T_b30) = true := by decide +kernel
theorem w1_b30_62 : (iP2 P18 I_b30_62 T_b30).wf = true := by decide +kernel
theorem k1_b30_62 : check .leaf (iP2 P18 I_b30_62 T_b30) = true := by decide +kernel
theorem w2_b30_62 : (iP3 P18 I_b30_62 T_b30).wf = true := by decide +kernel
theorem k2_b30_62 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP3 P18 I_b30_62 T_b30) = true := by decide +kernel
theorem w3_b30_62 : (iP4 P18 I_b30_62 T_b30).wf = true := by decide +kernel
theorem k3_b30_62 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP4 P18 I_b30_62 T_b30) = true := by decide +kernel
theorem bx_b30_62 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P18.lo:ℝ) ≤ l) (hi : l ≤ (P18.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_62.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_62.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_62 w0_b30_62 w1_b30_62 w2_b30_62 w3_b30_62 k0_b30_62 k1_b30_62 k2_b30_62 k3_b30_62 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_63 : Iv := ⟨(3/8), (25/64), (59591/100000), (31313/50000), (61121/100000), (24521/25000), (94001/100000), (4801/5000), (49/128)⟩
theorem ok_b30_63 : okI P19 I_b30_63 = true := by decide +kernel
theorem w0_b30_63 : (iP1 P19 I_b30_63 T_b30).wf = true := by decide +kernel
theorem k0_b30_63 : check (.cut 2 .leaf .leaf) (iP1 P19 I_b30_63 T_b30) = true := by decide +kernel
theorem w1_b30_63 : (iP2 P19 I_b30_63 T_b30).wf = true := by decide +kernel
theorem k1_b30_63 : check (.cut 2 .leaf .leaf) (iP2 P19 I_b30_63 T_b30) = true := by decide +kernel
theorem w2_b30_63 : (iP3 P19 I_b30_63 T_b30).wf = true := by decide +kernel
theorem k2_b30_63 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP3 P19 I_b30_63 T_b30) = true := by decide +kernel
theorem w3_b30_63 : (iP4 P19 I_b30_63 T_b30).wf = true := by decide +kernel
theorem k3_b30_63 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP4 P19 I_b30_63 T_b30) = true := by decide +kernel
theorem bx_b30_63 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P19.lo:ℝ) ≤ l) (hi : l ≤ (P19.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_63.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_63.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_63 w0_b30_63 w1_b30_63 w2_b30_63 w3_b30_63 k0_b30_63 k1_b30_63 k2_b30_63 k3_b30_63 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_64 : Iv := ⟨(3/8), (25/64), (30373/50000), (63793/100000), (62283/100000), (24521/25000), (94001/100000), (4801/5000), (49/128)⟩
theorem ok_b30_64 : okI P20 I_b30_64 = true := by decide +kernel
theorem w0_b30_64 : (iP1 P20 I_b30_64 T_b30).wf = true := by decide +kernel
theorem k0_b30_64 : check (.cut 2 .leaf .leaf) (iP1 P20 I_b30_64 T_b30) = true := by decide +kernel
theorem w1_b30_64 : (iP2 P20 I_b30_64 T_b30).wf = true := by decide +kernel
theorem k1_b30_64 : check (.cut 2 .leaf .leaf) (iP2 P20 I_b30_64 T_b30) = true := by decide +kernel
theorem w2_b30_64 : (iP3 P20 I_b30_64 T_b30).wf = true := by decide +kernel
theorem k2_b30_64 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P20 I_b30_64 T_b30) = true := by decide +kernel
theorem w3_b30_64 : (iP4 P20 I_b30_64 T_b30).wf = true := by decide +kernel
theorem k3_b30_64 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P20 I_b30_64 T_b30) = true := by decide +kernel
theorem bx_b30_64 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P20.lo:ℝ) ≤ l) (hi : l ≤ (P20.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_64.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_64.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_64 w0_b30_64 w1_b30_64 w2_b30_64 w3_b30_64 k0_b30_64 k1_b30_64 k2_b30_64 k3_b30_64 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_65 : Iv := ⟨(25/64), (13/32), (15361/25000), (32831/50000), (63577/100000), (94001/100000), (90079/100000), (4601/5000), (51/128)⟩
theorem ok_b30_65 : okI P12 I_b30_65 = true := by decide +kernel
theorem w0_b30_65 : (iP1 P12 I_b30_65 T_b30).wf = true := by decide +kernel
theorem k0_b30_65 : check (.cut 2 .leaf .leaf) (iP1 P12 I_b30_65 T_b30) = true := by decide +kernel
theorem w1_b30_65 : (iP2 P12 I_b30_65 T_b30).wf = true := by decide +kernel
theorem k1_b30_65 : check .leaf (iP2 P12 I_b30_65 T_b30) = true := by decide +kernel
theorem w2_b30_65 : (iP3 P12 I_b30_65 T_b30).wf = true := by decide +kernel
theorem k2_b30_65 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP3 P12 I_b30_65 T_b30) = true := by decide +kernel
theorem w3_b30_65 : (iP4 P12 I_b30_65 T_b30).wf = true := by decide +kernel
theorem k3_b30_65 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP4 P12 I_b30_65 T_b30) = true := by decide +kernel
theorem bx_b30_65 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P12.lo:ℝ) ≤ l) (hi : l ≤ (P12.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_65.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_65.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_65 w0_b30_65 w1_b30_65 w2_b30_65 w3_b30_65 k0_b30_65 k1_b30_65 k2_b30_65 k3_b30_65 M lo hi Y0 he0 he1 x0 x1 hr hw
end FPL.Disp.Mixed.Window
