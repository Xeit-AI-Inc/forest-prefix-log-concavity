import FPL.Disp.Mixed.Data

/-!
# 5.6(b) (computation) on [1.61, 2.51], part 021

Kernel checks of cells of the certificate of `FPL/Disp/Mixed/Window.lean`: on each cell four polynomials are positive.

S is claimed, not established.
-/

namespace FPL.Disp.Mixed.Window
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
def I_b30_66 : Iv := ⟨(13/32), (27/64), (30403/50000), (65051/100000), (7869/12500), (90079/100000), (17261/20000), (88173/100000), (53/128)⟩
theorem ok_b30_66 : okI P11 I_b30_66 = true := by decide +kernel
theorem w0_b30_66 : (iP1 P11 I_b30_66 T_b30).wf = true := by decide +kernel
theorem k0_b30_66 : check (.cut 2 .leaf .leaf) (iP1 P11 I_b30_66 T_b30) = true := by decide +kernel
theorem w1_b30_66 : (iP2 P11 I_b30_66 T_b30).wf = true := by decide +kernel
theorem k1_b30_66 : check .leaf (iP2 P11 I_b30_66 T_b30) = true := by decide +kernel
theorem w2_b30_66 : (iP3 P11 I_b30_66 T_b30).wf = true := by decide +kernel
theorem k2_b30_66 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P11 I_b30_66 T_b30) = true := by decide +kernel
theorem w3_b30_66 : (iP4 P11 I_b30_66 T_b30).wf = true := by decide +kernel
theorem k3_b30_66 : check (.cut 2 (.cut 2 .leaf (.cut 0 .leaf .leaf)) .leaf) (iP4 P11 I_b30_66 T_b30) = true := by decide +kernel
theorem bx_b30_66 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_66.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_66.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_66 w0_b30_66 w1_b30_66 w2_b30_66 w3_b30_66 k0_b30_66 k1_b30_66 k2_b30_66 k3_b30_66 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_67 : Iv := ⟨(27/64), (7/16), (62543/100000), (33403/50000), (64699/100000), (17261/20000), (82669/100000), (84469/100000), (55/128)⟩
theorem ok_b30_67 : okI P11 I_b30_67 = true := by decide +kernel
theorem w0_b30_67 : (iP1 P11 I_b30_67 T_b30).wf = true := by decide +kernel
theorem k0_b30_67 : check .leaf (iP1 P11 I_b30_67 T_b30) = true := by decide +kernel
theorem w1_b30_67 : (iP2 P11 I_b30_67 T_b30).wf = true := by decide +kernel
theorem k1_b30_67 : check .leaf (iP2 P11 I_b30_67 T_b30) = true := by decide +kernel
theorem w2_b30_67 : (iP3 P11 I_b30_67 T_b30).wf = true := by decide +kernel
theorem k2_b30_67 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P11 I_b30_67 T_b30) = true := by decide +kernel
theorem w3_b30_67 : (iP4 P11 I_b30_67 T_b30).wf = true := by decide +kernel
theorem k3_b30_67 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P11 I_b30_67 T_b30) = true := by decide +kernel
theorem bx_b30_67 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_67.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_67.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_67 w0_b30_67 w1_b30_67 w2_b30_67 w3_b30_67 k0_b30_67 k1_b30_67 k2_b30_67 k3_b30_67 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_68 : Iv := ⟨(13/32), (7/16), (1977/3125), (34649/50000), (8291/12500), (90079/100000), (82669/100000), (2697/3125), (27/64)⟩
theorem ok_b30_68 : okI P12 I_b30_68 = true := by decide +kernel
theorem w0_b30_68 : (iP1 P12 I_b30_68 T_b30).wf = true := by decide +kernel
theorem k0_b30_68 : check (.cut 2 .leaf .leaf) (iP1 P12 I_b30_68 T_b30) = true := by decide +kernel
theorem w1_b30_68 : (iP2 P12 I_b30_68 T_b30).wf = true := by decide +kernel
theorem k1_b30_68 : check .leaf (iP2 P12 I_b30_68 T_b30) = true := by decide +kernel
theorem w2_b30_68 : (iP3 P12 I_b30_68 T_b30).wf = true := by decide +kernel
theorem k2_b30_68 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P12 I_b30_68 T_b30) = true := by decide +kernel
theorem w3_b30_68 : (iP4 P12 I_b30_68 T_b30).wf = true := by decide +kernel
theorem k3_b30_68 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P12 I_b30_68 T_b30) = true := by decide +kernel
theorem bx_b30_68 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P12.lo:ℝ) ≤ l) (hi : l ≤ (P12.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_68.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_68.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_68 w0_b30_68 w1_b30_68 w2_b30_68 w3_b30_68 k0_b30_68 k1_b30_68 k2_b30_68 k3_b30_68 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_69 : Iv := ⟨(3/8), (25/64), (61889/100000), (66089/100000), (16003/25000), (24521/25000), (94001/100000), (4801/5000), (49/128)⟩
theorem ok_b30_69 : okI P13 I_b30_69 = true := by decide +kernel
theorem w0_b30_69 : (iP1 P13 I_b30_69 T_b30).wf = true := by decide +kernel
theorem k0_b30_69 : check (.cut 2 .leaf .leaf) (iP1 P13 I_b30_69 T_b30) = true := by decide +kernel
theorem w1_b30_69 : (iP2 P13 I_b30_69 T_b30).wf = true := by decide +kernel
theorem k1_b30_69 : check (.cut 2 .leaf .leaf) (iP2 P13 I_b30_69 T_b30) = true := by decide +kernel
theorem w2_b30_69 : (iP3 P13 I_b30_69 T_b30).wf = true := by decide +kernel
theorem k2_b30_69 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P13 I_b30_69 T_b30) = true := by decide +kernel
theorem w3_b30_69 : (iP4 P13 I_b30_69 T_b30).wf = true := by decide +kernel
theorem k3_b30_69 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P13 I_b30_69 T_b30) = true := by decide +kernel
theorem bx_b30_69 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P13.lo:ℝ) ≤ l) (hi : l ≤ (P13.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_69.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_69.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_69 w0_b30_69 w1_b30_69 w2_b30_69 w3_b30_69 k0_b30_69 k1_b30_69 k2_b30_69 k3_b30_69 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_70 : Iv := ⟨(25/64), (13/32), (63793/100000), (13601/20000), (65923/100000), (94001/100000), (90079/100000), (4601/5000), (51/128)⟩
theorem ok_b30_70 : okI P13 I_b30_70 = true := by decide +kernel
theorem w0_b30_70 : (iP1 P13 I_b30_70 T_b30).wf = true := by decide +kernel
theorem k0_b30_70 : check (.cut 2 .leaf .leaf) (iP1 P13 I_b30_70 T_b30) = true := by decide +kernel
theorem w1_b30_70 : (iP2 P13 I_b30_70 T_b30).wf = true := by decide +kernel
theorem k1_b30_70 : check (.cut 2 .leaf .leaf) (iP2 P13 I_b30_70 T_b30) = true := by decide +kernel
theorem w2_b30_70 : (iP3 P13 I_b30_70 T_b30).wf = true := by decide +kernel
theorem k2_b30_70 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P13 I_b30_70 T_b30) = true := by decide +kernel
theorem w3_b30_70 : (iP4 P13 I_b30_70 T_b30).wf = true := by decide +kernel
theorem k3_b30_70 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P13 I_b30_70 T_b30) = true := by decide +kernel
theorem bx_b30_70 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P13.lo:ℝ) ≤ l) (hi : l ≤ (P13.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_70.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_70.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_70 w0_b30_70 w1_b30_70 w2_b30_70 w3_b30_70 k0_b30_70 k1_b30_70 k2_b30_70 k3_b30_70 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_71 : Iv := ⟨(3/8), (13/32), (12827/20000), (35147/50000), (67263/100000), (24521/25000), (90079/100000), (47/50), (25/64)⟩
theorem ok_b30_71 : okI P14 I_b30_71 = true := by decide +kernel
theorem w0_b30_71 : (iP1 P14 I_b30_71 T_b30).wf = true := by decide +kernel
theorem k0_b30_71 : check (.cut 2 .leaf .leaf) (iP1 P14 I_b30_71 T_b30) = true := by decide +kernel
theorem w1_b30_71 : (iP2 P14 I_b30_71 T_b30).wf = true := by decide +kernel
theorem k1_b30_71 : check (.cut 2 .leaf .leaf) (iP2 P14 I_b30_71 T_b30) = true := by decide +kernel
theorem w2_b30_71 : (iP3 P14 I_b30_71 T_b30).wf = true := by decide +kernel
theorem k2_b30_71 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P14 I_b30_71 T_b30) = true := by decide +kernel
theorem w3_b30_71 : (iP4 P14 I_b30_71 T_b30).wf = true := by decide +kernel
theorem k3_b30_71 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P14 I_b30_71 T_b30) = true := by decide +kernel
theorem bx_b30_71 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P14.lo:ℝ) ≤ l) (hi : l ≤ (P14.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_71.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_71.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_71 w0_b30_71 w1_b30_71 w2_b30_71 w3_b30_71 k0_b30_71 k1_b30_71 k2_b30_71 k3_b30_71 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_72 : Iv := ⟨(13/32), (7/16), (32831/50000), (9263/12500), (69973/100000), (90079/100000), (82669/100000), (2697/3125), (27/64)⟩
theorem ok_b30_72 : okI P4 I_b30_72 = true := by decide +kernel
theorem w0_b30_72 : (iP1 P4 I_b30_72 T_b30).wf = true := by decide +kernel
theorem k0_b30_72 : check (.cut 2 .leaf .leaf) (iP1 P4 I_b30_72 T_b30) = true := by decide +kernel
theorem w1_b30_72 : (iP2 P4 I_b30_72 T_b30).wf = true := by decide +kernel
theorem k1_b30_72 : check (.cut 2 .leaf .leaf) (iP2 P4 I_b30_72 T_b30) = true := by decide +kernel
theorem w2_b30_72 : (iP3 P4 I_b30_72 T_b30).wf = true := by decide +kernel
theorem k2_b30_72 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P4 I_b30_72 T_b30) = true := by decide +kernel
theorem w3_b30_72 : (iP4 P4 I_b30_72 T_b30).wf = true := by decide +kernel
theorem k3_b30_72 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P4 I_b30_72 T_b30) = true := by decide +kernel
theorem bx_b30_72 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_72.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_72.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_72 w0_b30_72 w1_b30_72 w2_b30_72 w3_b30_72 k0_b30_72 k1_b30_72 k2_b30_72 k3_b30_72 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_73 : Iv := ⟨(7/16), (1/2), (257/400), (76197/100000), (70403/100000), (82669/100000), (13863/20000), (9471/12500), (15/32)⟩
theorem ok_b30_73 : okI P3 I_b30_73 = true := by decide +kernel
theorem w0_b30_73 : (iP1 P3 I_b30_73 T_b30).wf = true := by decide +kernel
theorem k0_b30_73 : check .leaf (iP1 P3 I_b30_73 T_b30) = true := by decide +kernel
theorem w1_b30_73 : (iP2 P3 I_b30_73 T_b30).wf = true := by decide +kernel
theorem k1_b30_73 : check .leaf (iP2 P3 I_b30_73 T_b30) = true := by decide +kernel
theorem w2_b30_73 : (iP3 P3 I_b30_73 T_b30).wf = true := by decide +kernel
theorem k2_b30_73 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P3 I_b30_73 T_b30) = true := by decide +kernel
theorem w3_b30_73 : (iP4 P3 I_b30_73 T_b30).wf = true := by decide +kernel
theorem k3_b30_73 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P3 I_b30_73 T_b30) = true := by decide +kernel
theorem bx_b30_73 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_73.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_73.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_73 w0_b30_73 w1_b30_73 w2_b30_73 w3_b30_73 k0_b30_73 k1_b30_73 k2_b30_73 k3_b30_73 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_74 : Iv := ⟨(7/16), (1/2), (34649/50000), (40657/50000), (2359/3125), (82669/100000), (13863/20000), (9471/12500), (15/32)⟩
theorem ok_b30_74 : okI P4 I_b30_74 = true := by decide +kernel
theorem w0_b30_74 : (iP1 P4 I_b30_74 T_b30).wf = true := by decide +kernel
theorem k0_b30_74 : check (.cut 2 .leaf .leaf) (iP1 P4 I_b30_74 T_b30) = true := by decide +kernel
theorem w1_b30_74 : (iP2 P4 I_b30_74 T_b30).wf = true := by decide +kernel
theorem k1_b30_74 : check .leaf (iP2 P4 I_b30_74 T_b30) = true := by decide +kernel
theorem w2_b30_74 : (iP3 P4 I_b30_74 T_b30).wf = true := by decide +kernel
theorem k2_b30_74 : check (.cut 2 .leaf .leaf) (iP3 P4 I_b30_74 T_b30) = true := by decide +kernel
theorem w3_b30_74 : (iP4 P4 I_b30_74 T_b30).wf = true := by decide +kernel
theorem k3_b30_74 : check (.cut 2 .leaf .leaf) (iP4 P4 I_b30_74 T_b30) = true := by decide +kernel
theorem bx_b30_74 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_74.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_74.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_74 w0_b30_74 w1_b30_74 w2_b30_74 w3_b30_74 k0_b30_74 k1_b30_74 k2_b30_74 k3_b30_74 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_75 : Iv := ⟨(1/2), (9/16), (11811/20000), (70911/100000), (1629/2500), (13863/20000), (57537/100000), (15813/25000), (17/32)⟩
theorem ok_b30_75 : okI P5 I_b30_75 = true := by decide +kernel
theorem w0_b30_75 : (iP1 P5 I_b30_75 T_b30).wf = true := by decide +kernel
theorem k0_b30_75 : check .leaf (iP1 P5 I_b30_75 T_b30) = true := by decide +kernel
theorem w1_b30_75 : (iP2 P5 I_b30_75 T_b30).wf = true := by decide +kernel
theorem k1_b30_75 : check .leaf (iP2 P5 I_b30_75 T_b30) = true := by decide +kernel
theorem w2_b30_75 : (iP3 P5 I_b30_75 T_b30).wf = true := by decide +kernel
theorem k2_b30_75 : check (.cut 2 .leaf .leaf) (iP3 P5 I_b30_75 T_b30) = true := by decide +kernel
theorem w3_b30_75 : (iP4 P5 I_b30_75 T_b30).wf = true := by decide +kernel
theorem k3_b30_75 : check (.cut 2 .leaf .leaf) (iP4 P5 I_b30_75 T_b30) = true := by decide +kernel
theorem bx_b30_75 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_75.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_75.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_75 w0_b30_75 w1_b30_75 w2_b30_75 w3_b30_75 k0_b30_75 k1_b30_75 k2_b30_75 k3_b30_75 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_76 : Iv := ⟨(9/16), (5/8), (403/625), (76401/100000), (70619/100000), (57537/100000), (47001/100000), (52129/100000), (19/32)⟩
theorem ok_b30_76 : okI P5 I_b30_76 = true := by decide +kernel
theorem w0_b30_76 : (iP1 P5 I_b30_76 T_b30).wf = true := by decide +kernel
theorem k0_b30_76 : check .leaf (iP1 P5 I_b30_76 T_b30) = true := by decide +kernel
theorem w1_b30_76 : (iP2 P5 I_b30_76 T_b30).wf = true := by decide +kernel
theorem k1_b30_76 : check .leaf (iP2 P5 I_b30_76 T_b30) = true := by decide +kernel
theorem w2_b30_76 : (iP3 P5 I_b30_76 T_b30).wf = true := by decide +kernel
theorem k2_b30_76 : check .leaf (iP3 P5 I_b30_76 T_b30) = true := by decide +kernel
theorem w3_b30_76 : (iP4 P5 I_b30_76 T_b30).wf = true := by decide +kernel
theorem k3_b30_76 : check .leaf (iP4 P5 I_b30_76 T_b30) = true := by decide +kernel
theorem bx_b30_76 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_76.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_76.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_76 w0_b30_76 w1_b30_76 w2_b30_76 w3_b30_76 k0_b30_76 k1_b30_76 k2_b30_76 k3_b30_76 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_77 : Iv := ⟨(1/2), (5/8), (32551/50000), (16549/20000), (74313/100000), (13863/20000), (47001/100000), (1798/3125), (9/16)⟩
theorem ok_b30_77 : okI P6 I_b30_77 = true := by decide +kernel
theorem w0_b30_77 : (iP1 P6 I_b30_77 T_b30).wf = true := by decide +kernel
theorem k0_b30_77 : check .leaf (iP1 P6 I_b30_77 T_b30) = true := by decide +kernel
theorem w1_b30_77 : (iP2 P6 I_b30_77 T_b30).wf = true := by decide +kernel
theorem k1_b30_77 : check .leaf (iP2 P6 I_b30_77 T_b30) = true := by decide +kernel
theorem w2_b30_77 : (iP3 P6 I_b30_77 T_b30).wf = true := by decide +kernel
theorem k2_b30_77 : check (.cut 2 .leaf .leaf) (iP3 P6 I_b30_77 T_b30) = true := by decide +kernel
theorem w3_b30_77 : (iP4 P6 I_b30_77 T_b30).wf = true := by decide +kernel
theorem k3_b30_77 : check (.cut 2 .leaf .leaf) (iP4 P6 I_b30_77 T_b30) = true := by decide +kernel
theorem bx_b30_77 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_77.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_77.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_77 w0_b30_77 w1_b30_77 w2_b30_77 w3_b30_77 k0_b30_77 k1_b30_77 k2_b30_77 k3_b30_77 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_78 : Iv := ⟨(1/2), (5/8), (70803/100000), (94341/100000), (2602/3125), (13863/20000), (47001/100000), (1798/3125), (9/16)⟩
theorem ok_b30_78 : okI P2 I_b30_78 = true := by decide +kernel
theorem w0_b30_78 : (iP1 P2 I_b30_78 T_b30).wf = true := by decide +kernel
theorem k0_b30_78 : check .leaf (iP1 P2 I_b30_78 T_b30) = true := by decide +kernel
theorem w1_b30_78 : (iP2 P2 I_b30_78 T_b30).wf = true := by decide +kernel
theorem k1_b30_78 : check .leaf (iP2 P2 I_b30_78 T_b30) = true := by decide +kernel
theorem w2_b30_78 : (iP3 P2 I_b30_78 T_b30).wf = true := by decide +kernel
theorem k2_b30_78 : check (.cut 2 .leaf .leaf) (iP3 P2 I_b30_78 T_b30) = true := by decide +kernel
theorem w3_b30_78 : (iP4 P2 I_b30_78 T_b30).wf = true := by decide +kernel
theorem k3_b30_78 : check .leaf (iP4 P2 I_b30_78 T_b30) = true := by decide +kernel
theorem bx_b30_78 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_78.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_78.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_78 w0_b30_78 w1_b30_78 w2_b30_78 w3_b30_78 k0_b30_78 k1_b30_78 k2_b30_78 k3_b30_78 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_79 : Iv := ⟨(5/8), (3/4), (34813/50000), (21173/20000), (4469/5000), (47001/100000), (28769/100000), (37469/100000), (11/16)⟩
theorem ok_b30_79 : okI P0 I_b30_79 = true := by decide +kernel
theorem w0_b30_79 : (iP1 P0 I_b30_79 T_b30).wf = true := by decide +kernel
theorem k0_b30_79 : check .leaf (iP1 P0 I_b30_79 T_b30) = true := by decide +kernel
theorem w1_b30_79 : (iP2 P0 I_b30_79 T_b30).wf = true := by decide +kernel
theorem k1_b30_79 : check .leaf (iP2 P0 I_b30_79 T_b30) = true := by decide +kernel
theorem w2_b30_79 : (iP3 P0 I_b30_79 T_b30).wf = true := by decide +kernel
theorem k2_b30_79 : check .leaf (iP3 P0 I_b30_79 T_b30) = true := by decide +kernel
theorem w3_b30_79 : (iP4 P0 I_b30_79 T_b30).wf = true := by decide +kernel
theorem k3_b30_79 : check .leaf (iP4 P0 I_b30_79 T_b30) = true := by decide +kernel
theorem bx_b30_79 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_79.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_79.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_79 w0_b30_79 w1_b30_79 w2_b30_79 w3_b30_79 k0_b30_79 k1_b30_79 k2_b30_79 k3_b30_79 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_80 : Iv := ⟨(3/4), (7/8), (15837/20000), (116197/100000), (19879/20000), (28769/100000), (6677/50000), (20763/100000), (13/16)⟩
theorem ok_b30_80 : okI P0 I_b30_80 = true := by decide +kernel
theorem w0_b30_80 : (iP1 P0 I_b30_80 T_b30).wf = true := by decide +kernel
theorem k0_b30_80 : check .leaf (iP1 P0 I_b30_80 T_b30) = true := by decide +kernel
theorem w1_b30_80 : (iP2 P0 I_b30_80 T_b30).wf = true := by decide +kernel
theorem k1_b30_80 : check .leaf (iP2 P0 I_b30_80 T_b30) = true := by decide +kernel
theorem w2_b30_80 : (iP3 P0 I_b30_80 T_b30).wf = true := by decide +kernel
theorem k2_b30_80 : check .leaf (iP3 P0 I_b30_80 T_b30) = true := by decide +kernel
theorem w3_b30_80 : (iP4 P0 I_b30_80 T_b30).wf = true := by decide +kernel
theorem k3_b30_80 : check .leaf (iP4 P0 I_b30_80 T_b30) = true := by decide +kernel
theorem bx_b30_80 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_80.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_80.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_80 w0_b30_80 w1_b30_80 w2_b30_80 w3_b30_80 k0_b30_80 k1_b30_80 k2_b30_80 k3_b30_80 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_81 : Iv := ⟨(7/8), (1), (8791/10000), (125561/100000), (108499/100000), (6677/50000), (0), (0), (1)⟩
theorem ok_b30_81 : okI P0 I_b30_81 = true := by decide +kernel
theorem w0_b30_81 : (iP1 P0 I_b30_81 T_b30).wf = true := by decide +kernel
theorem k0_b30_81 : check .leaf (iP1 P0 I_b30_81 T_b30) = true := by decide +kernel
theorem w1_b30_81 : (iP2 P0 I_b30_81 T_b30).wf = true := by decide +kernel
theorem k1_b30_81 : check .leaf (iP2 P0 I_b30_81 T_b30) = true := by decide +kernel
theorem w2_b30_81 : (iP3 P0 I_b30_81 T_b30).wf = true := by decide +kernel
theorem k2_b30_81 : check .leaf (iP3 P0 I_b30_81 T_b30) = true := by decide +kernel
theorem w3_b30_81 : (iP4 P0 I_b30_81 T_b30).wf = true := by decide +kernel
theorem k3_b30_81 : check .leaf (iP4 P0 I_b30_81 T_b30) = true := by decide +kernel
theorem bx_b30_81 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_81.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_81.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_81 w0_b30_81 w1_b30_81 w2_b30_81 w3_b30_81 k0_b30_81 k1_b30_81 k2_b30_81 k3_b30_81 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c21_0 : Iv := ⟨(0), (1/512), (0), (61/12500), (123/50000), (0), (623833/100000), (77979/12500), (1)⟩
theorem ok_c21_0 : okT P0 I_c21_0 = true := by decide +kernel
theorem w0_c21_0 : (tP1 P0 I_c21_0 T_c21).wf = true := by decide +kernel
theorem k0_c21_0 : check .leaf (tP1 P0 I_c21_0 T_c21) = true := by decide +kernel
theorem w1_c21_0 : (tP2 P0 I_c21_0 T_c21).wf = true := by decide +kernel
theorem k1_c21_0 : check .leaf (tP2 P0 I_c21_0 T_c21) = true := by decide +kernel
theorem w2_c21_0 : (tP3 P0 I_c21_0 T_c21).wf = true := by decide +kernel
theorem k2_c21_0 : check .leaf (tP3 P0 I_c21_0 T_c21) = true := by decide +kernel
theorem w3_c21_0 : (tP4 P0 I_c21_0 T_c21).wf = true := by decide +kernel
theorem k3_c21_0 : check .leaf (tP4 P0 I_c21_0 T_c21) = true := by decide +kernel
theorem bx_c21_0 {l Y x w1 w2 : ℝ} (M : MsgOk T_c21.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he1 : Real.exp (-Y) ≤ (I_c21_0.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c21 l Y x w1 w2 :=
  tail_sound ok_c21_0 w0_c21_0 w1_c21_0 w2_c21_0 w3_c21_0 k0_c21_0 k1_c21_0 k2_c21_0 k3_c21_0 M lo hi Y0 he1 x0 x1 hr
def I_c21_1 : Iv := ⟨(1/512), (1/256), (313/100000), (39/4000), (323/50000), (623833/100000), (277259/50000), (116657/20000), (3/1024)⟩
theorem ok_c21_1 : okI P0 I_c21_1 = true := by decide +kernel
theorem w0_c21_1 : (iP1 P0 I_c21_1 T_c21).wf = true := by decide +kernel
theorem k0_c21_1 : check .leaf (iP1 P0 I_c21_1 T_c21) = true := by decide +kernel
theorem w1_c21_1 : (iP2 P0 I_c21_1 T_c21).wf = true := by decide +kernel
theorem k1_c21_1 : check .leaf (iP2 P0 I_c21_1 T_c21) = true := by decide +kernel
theorem w2_c21_1 : (iP3 P0 I_c21_1 T_c21).wf = true := by decide +kernel
theorem k2_c21_1 : check .leaf (iP3 P0 I_c21_1 T_c21) = true := by decide +kernel
theorem w3_c21_1 : (iP4 P0 I_c21_1 T_c21).wf = true := by decide +kernel
theorem k3_c21_1 : check .leaf (iP4 P0 I_c21_1 T_c21) = true := by decide +kernel
theorem bx_c21_1 {l Y x w1 w2 : ℝ} (M : MsgOk T_c21.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c21_1.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c21_1.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c21 l Y x w1 w2 :=
  int_sound ok_c21_1 w0_c21_1 w1_c21_1 w2_c21_1 w3_c21_1 k0_c21_1 k1_c21_1 k2_c21_1 k3_c21_1 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c21_2 : Iv := ⟨(1/256), (1/128), (313/50000), (1941/100000), (1287/100000), (277259/50000), (121301/25000), (513971/100000), (3/512)⟩
theorem ok_c21_2 : okI P0 I_c21_2 = true := by decide +kernel
theorem w0_c21_2 : (iP1 P0 I_c21_2 T_c21).wf = true := by decide +kernel
theorem k0_c21_2 : check .leaf (iP1 P0 I_c21_2 T_c21) = true := by decide +kernel
theorem w1_c21_2 : (iP2 P0 I_c21_2 T_c21).wf = true := by decide +kernel
theorem k1_c21_2 : check .leaf (iP2 P0 I_c21_2 T_c21) = true := by decide +kernel
theorem w2_c21_2 : (iP3 P0 I_c21_2 T_c21).wf = true := by decide +kernel
theorem k2_c21_2 : check .leaf (iP3 P0 I_c21_2 T_c21) = true := by decide +kernel
theorem w3_c21_2 : (iP4 P0 I_c21_2 T_c21).wf = true := by decide +kernel
theorem k3_c21_2 : check .leaf (iP4 P0 I_c21_2 T_c21) = true := by decide +kernel
theorem bx_c21_2 {l Y x w1 w2 : ℝ} (M : MsgOk T_c21.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c21_2.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c21_2.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c21 l Y x w1 w2 :=
  int_sound ok_c21_2 w0_c21_2 w1_c21_2 w2_c21_2 w3_c21_2 k0_c21_2 k1_c21_2 k2_c21_2 k3_c21_2 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c21_3 : Iv := ⟨(1/128), (1/64), (1249/100000), (1923/50000), (1279/50000), (121301/25000), (415889/100000), (27791/6250), (3/256)⟩
theorem ok_c21_3 : okI P0 I_c21_3 = true := by decide +kernel
theorem w0_c21_3 : (iP1 P0 I_c21_3 T_c21).wf = true := by decide +kernel
theorem k0_c21_3 : check (.cut 2 .leaf .leaf) (iP1 P0 I_c21_3 T_c21) = true := by decide +kernel
theorem w1_c21_3 : (iP2 P0 I_c21_3 T_c21).wf = true := by decide +kernel
theorem k1_c21_3 : check .leaf (iP2 P0 I_c21_3 T_c21) = true := by decide +kernel
theorem w2_c21_3 : (iP3 P0 I_c21_3 T_c21).wf = true := by decide +kernel
theorem k2_c21_3 : check .leaf (iP3 P0 I_c21_3 T_c21) = true := by decide +kernel
theorem w3_c21_3 : (iP4 P0 I_c21_3 T_c21).wf = true := by decide +kernel
theorem k3_c21_3 : check .leaf (iP4 P0 I_c21_3 T_c21) = true := by decide +kernel
theorem bx_c21_3 {l Y x w1 w2 : ℝ} (M : MsgOk T_c21.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c21_3.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c21_3.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c21 l Y x w1 w2 :=
  int_sound ok_c21_3 w0_c21_3 w1_c21_3 w2_c21_3 w3_c21_3 k0_c21_3 k1_c21_3 k2_c21_3 k3_c21_3 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c21_4 : Iv := ⟨(1/64), (1/32), (621/25000), (7551/100000), (5051/100000), (415889/100000), (173287/50000), (375341/100000), (3/128)⟩
theorem ok_c21_4 : okI P0 I_c21_4 = true := by decide +kernel
theorem w0_c21_4 : (iP1 P0 I_c21_4 T_c21).wf = true := by decide +kernel
theorem k0_c21_4 : check (.cut 2 .leaf .leaf) (iP1 P0 I_c21_4 T_c21) = true := by decide +kernel
theorem w1_c21_4 : (iP2 P0 I_c21_4 T_c21).wf = true := by decide +kernel
theorem k1_c21_4 : check (.cut 2 .leaf .leaf) (iP2 P0 I_c21_4 T_c21) = true := by decide +kernel
theorem w2_c21_4 : (iP3 P0 I_c21_4 T_c21).wf = true := by decide +kernel
theorem k2_c21_4 : check (.cut 2 .leaf .leaf) (iP3 P0 I_c21_4 T_c21) = true := by decide +kernel
theorem w3_c21_4 : (iP4 P0 I_c21_4 T_c21).wf = true := by decide +kernel
theorem k3_c21_4 : check (.cut 2 .leaf .leaf) (iP4 P0 I_c21_4 T_c21) = true := by decide +kernel
theorem bx_c21_4 {l Y x w1 w2 : ℝ} (M : MsgOk T_c21.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c21_4.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c21_4.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c21 l Y x w1 w2 :=
  int_sound ok_c21_4 w0_c21_4 w1_c21_4 w2_c21_4 w3_c21_4 k0_c21_4 k1_c21_4 k2_c21_4 k3_c21_4 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c21_5 : Iv := ⟨(1/32), (1/16), (1227/25000), (3643/25000), (4929/50000), (173287/50000), (13863/5000), (153013/50000), (3/64)⟩
theorem ok_c21_5 : okI P0 I_c21_5 = true := by decide +kernel
theorem w0_c21_5 : (iP1 P0 I_c21_5 T_c21).wf = true := by decide +kernel
theorem k0_c21_5 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_c21_5 T_c21) = true := by decide +kernel
theorem w1_c21_5 : (iP2 P0 I_c21_5 T_c21).wf = true := by decide +kernel
theorem k1_c21_5 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P0 I_c21_5 T_c21) = true := by decide +kernel
theorem w2_c21_5 : (iP3 P0 I_c21_5 T_c21).wf = true := by decide +kernel
theorem k2_c21_5 : check (.cut 2 .leaf .leaf) (iP3 P0 I_c21_5 T_c21) = true := by decide +kernel
theorem w3_c21_5 : (iP4 P0 I_c21_5 T_c21).wf = true := by decide +kernel
theorem k3_c21_5 : check (.cut 2 .leaf .leaf) (iP4 P0 I_c21_5 T_c21) = true := by decide +kernel
theorem bx_c21_5 {l Y x w1 w2 : ℝ} (M : MsgOk T_c21.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c21_5.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c21_5.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c21 l Y x w1 w2 :=
  int_sound ok_c21_5 w0_c21_5 w1_c21_5 w2_c21_5 w3_c21_5 k0_c21_5 k1_c21_5 k2_c21_5 k3_c21_5 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c21_6 : Iv := ⟨(1/16), (3/32), (9587/100000), (5283/25000), (15527/100000), (13863/5000), (236713/100000), (7967/3125), (5/64)⟩
theorem ok_c21_6 : okI P0 I_c21_6 = true := by decide +kernel
theorem w0_c21_6 : (iP1 P0 I_c21_6 T_c21).wf = true := by decide +kernel
theorem k0_c21_6 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_c21_6 T_c21) = true := by decide +kernel
theorem w1_c21_6 : (iP2 P0 I_c21_6 T_c21).wf = true := by decide +kernel
theorem k1_c21_6 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 (.cut 1 .leaf .leaf) .leaf) .leaf)) .leaf) (iP2 P0 I_c21_6 T_c21) = true := by decide +kernel
theorem w2_c21_6 : (iP3 P0 I_c21_6 T_c21).wf = true := by decide +kernel
theorem k2_c21_6 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P0 I_c21_6 T_c21) = true := by decide +kernel
theorem w3_c21_6 : (iP4 P0 I_c21_6 T_c21).wf = true := by decide +kernel
theorem k3_c21_6 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 (.cut 1 (.cut 2 .leaf .leaf) (.cut 2 .leaf .leaf)) (.cut 1 .leaf .leaf)) .leaf)) .leaf) (iP4 P0 I_c21_6 T_c21) = true := by decide +kernel
theorem bx_c21_6 {l Y x w1 w2 : ℝ} (M : MsgOk T_c21.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c21_6.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c21_6.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c21 l Y x w1 w2 :=
  int_sound ok_c21_6 w0_c21_6 w1_c21_6 w2_c21_6 w3_c21_6 k0_c21_6 k1_c21_6 k2_c21_6 k3_c21_6 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c21_7 : Iv := ⟨(3/32), (1/8), (14057/100000), (3411/12500), (5223/25000), (236713/100000), (41589/20000), (221297/100000), (7/64)⟩
theorem ok_c21_7 : okI P0 I_c21_7 = true := by decide +kernel
theorem w0_c21_7 : (iP1 P0 I_c21_7 T_c21).wf = true := by decide +kernel
theorem k0_c21_7 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_c21_7 T_c21) = true := by decide +kernel
theorem w1_c21_7 : (iP2 P0 I_c21_7 T_c21).wf = true := by decide +kernel
theorem k1_c21_7 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP2 P0 I_c21_7 T_c21) = true := by decide +kernel
theorem w2_c21_7 : (iP3 P0 I_c21_7 T_c21).wf = true := by decide +kernel
theorem k2_c21_7 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P0 I_c21_7 T_c21) = true := by decide +kernel
theorem w3_c21_7 : (iP4 P0 I_c21_7 T_c21).wf = true := by decide +kernel
theorem k3_c21_7 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) (.cut 2 .leaf .leaf)) (iP4 P0 I_c21_7 T_c21) = true := by decide +kernel
theorem bx_c21_7 {l Y x w1 w2 : ℝ} (M : MsgOk T_c21.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c21_7.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c21_7.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c21 l Y x w1 w2 :=
  int_sound ok_c21_7 w0_c21_7 w1_c21_7 w2_c21_7 w3_c21_7 k0_c21_7 k1_c21_7 k2_c21_7 k3_c21_7 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c21_8 : Iv := ⟨(1/8), (5/32), (573/3125), (33087/100000), (812/3125), (41589/20000), (18563/10000), (39233/20000), (9/64)⟩
theorem ok_c21_8 : okI P0 I_c21_8 = true := by decide +kernel
theorem w0_c21_8 : (iP1 P0 I_c21_8 T_c21).wf = true := by decide +kernel
theorem k0_c21_8 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_c21_8 T_c21) = true := by decide +kernel
theorem w1_c21_8 : (iP2 P0 I_c21_8 T_c21).wf = true := by decide +kernel
theorem k1_c21_8 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P0 I_c21_8 T_c21) = true := by decide +kernel
theorem w2_c21_8 : (iP3 P0 I_c21_8 T_c21).wf = true := by decide +kernel
theorem k2_c21_8 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P0 I_c21_8 T_c21) = true := by decide +kernel
theorem w3_c21_8 : (iP4 P0 I_c21_8 T_c21).wf = true := by decide +kernel
theorem k3_c21_8 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P0 I_c21_8 T_c21) = true := by decide +kernel
theorem bx_c21_8 {l Y x w1 w2 : ℝ} (M : MsgOk T_c21.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c21_8.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c21_8.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c21 l Y x w1 w2 :=
  int_sound ok_c21_8 w0_c21_8 w1_c21_8 w2_c21_8 w3_c21_8 k0_c21_8 k1_c21_8 k2_c21_8 k3_c21_8 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c21_9 : Iv := ⟨(5/32), (3/16), (22439/100000), (4821/12500), (3083/10000), (18563/10000), (83699/50000), (88049/50000), (11/64)⟩
theorem ok_c21_9 : okI P0 I_c21_9 = true := by decide +kernel
theorem w0_c21_9 : (iP1 P0 I_c21_9 T_c21).wf = true := by decide +kernel
theorem k0_c21_9 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_c21_9 T_c21) = true := by decide +kernel
theorem w1_c21_9 : (iP2 P0 I_c21_9 T_c21).wf = true := by decide +kernel
theorem k1_c21_9 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P0 I_c21_9 T_c21) = true := by decide +kernel
theorem w2_c21_9 : (iP3 P0 I_c21_9 T_c21).wf = true := by decide +kernel
theorem k2_c21_9 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P0 I_c21_9 T_c21) = true := by decide +kernel
theorem w3_c21_9 : (iP4 P0 I_c21_9 T_c21).wf = true := by decide +kernel
theorem k3_c21_9 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P0 I_c21_9 T_c21) = true := by decide +kernel
theorem bx_c21_9 {l Y x w1 w2 : ℝ} (M : MsgOk T_c21.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c21_9.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c21_9.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c21 l Y x w1 w2 :=
  int_sound ok_c21_9 w0_c21_9 w1_c21_9 w2_c21_9 w3_c21_9 k0_c21_9 k1_c21_9 k2_c21_9 k3_c21_9 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c21_10 : Iv := ⟨(3/16), (1/4), (1319/5000), (1522/3125), (7633/20000), (83699/50000), (13863/10000), (75991/50000), (7/32)⟩
theorem ok_c21_10 : okI P0 I_c21_10 = true := by decide +kernel
theorem w0_c21_10 : (iP1 P0 I_c21_10 T_c21).wf = true := by decide +kernel
theorem k0_c21_10 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_c21_10 T_c21) = true := by decide +kernel
theorem w1_c21_10 : (iP2 P0 I_c21_10 T_c21).wf = true := by decide +kernel
theorem k1_c21_10 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP2 P0 I_c21_10 T_c21) = true := by decide +kernel
theorem w2_c21_10 : (iP3 P0 I_c21_10 T_c21).wf = true := by decide +kernel
theorem k2_c21_10 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf .leaf)) (iP3 P0 I_c21_10 T_c21) = true := by decide +kernel
theorem w3_c21_10 : (iP4 P0 I_c21_10 T_c21).wf = true := by decide +kernel
theorem k3_c21_10 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf (.cut 1 .leaf .leaf))) .leaf) (.cut 2 .leaf .leaf)) (iP4 P0 I_c21_10 T_c21) = true := by decide +kernel
theorem bx_c21_10 {l Y x w1 w2 : ℝ} (M : MsgOk T_c21.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c21_10.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c21_10.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c21 l Y x w1 w2 :=
  int_sound ok_c21_10 w0_c21_10 w1_c21_10 w2_c21_10 w3_c21_10 k0_c21_10 k1_c21_10 k2_c21_10 k3_c21_10 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c21_11 : Iv := ⟨(1/4), (9/32), (1353/4000), (22851/50000), (39941/100000), (13863/10000), (31713/25000), (66283/50000), (17/64)⟩
theorem ok_c21_11 : okI P1 I_c21_11 = true := by decide +kernel
theorem w0_c21_11 : (iP1 P1 I_c21_11 T_c21).wf = true := by decide +kernel
theorem k0_c21_11 : check (.cut 2 .leaf .leaf) (iP1 P1 I_c21_11 T_c21) = true := by decide +kernel
theorem w1_c21_11 : (iP2 P1 I_c21_11 T_c21).wf = true := by decide +kernel
theorem k1_c21_11 : check (.cut 2 .leaf .leaf) (iP2 P1 I_c21_11 T_c21) = true := by decide +kernel
theorem w2_c21_11 : (iP3 P1 I_c21_11 T_c21).wf = true := by decide +kernel
theorem k2_c21_11 : check (.cut 2 .leaf .leaf) (iP3 P1 I_c21_11 T_c21) = true := by decide +kernel
theorem w3_c21_11 : (iP4 P1 I_c21_11 T_c21).wf = true := by decide +kernel
theorem k3_c21_11 : check (.cut 2 .leaf .leaf) (iP4 P1 I_c21_11 T_c21) = true := by decide +kernel
theorem bx_c21_11 {l Y x w1 w2 : ℝ} (M : MsgOk T_c21.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c21_11.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c21_11.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c21 l Y x w1 w2 :=
  int_sound ok_c21_11 w0_c21_11 w1_c21_11 w2_c21_11 w3_c21_11 k0_c21_11 k1_c21_11 k2_c21_11 k3_c21_11 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c21_12 : Iv := ⟨(9/32), (5/16), (37349/100000), (49697/100000), (8743/20000), (31713/25000), (29079/25000), (30361/25000), (19/64)⟩
theorem ok_c21_12 : okI P1 I_c21_12 = true := by decide +kernel
theorem w0_c21_12 : (iP1 P1 I_c21_12 T_c21).wf = true := by decide +kernel
theorem k0_c21_12 : check (.cut 2 .leaf .leaf) (iP1 P1 I_c21_12 T_c21) = true := by decide +kernel
theorem w1_c21_12 : (iP2 P1 I_c21_12 T_c21).wf = true := by decide +kernel
theorem k1_c21_12 : check (.cut 2 .leaf .leaf) (iP2 P1 I_c21_12 T_c21) = true := by decide +kernel
theorem w2_c21_12 : (iP3 P1 I_c21_12 T_c21).wf = true := by decide +kernel
theorem k2_c21_12 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P1 I_c21_12 T_c21) = true := by decide +kernel
theorem w3_c21_12 : (iP4 P1 I_c21_12 T_c21).wf = true := by decide +kernel
theorem k3_c21_12 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P1 I_c21_12 T_c21) = true := by decide +kernel
theorem bx_c21_12 {l Y x w1 w2 : ℝ} (M : MsgOk T_c21.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c21_12.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c21_12.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c21 l Y x w1 w2 :=
  int_sound ok_c21_12 w0_c21_12 w1_c21_12 w2_c21_12 w3_c21_12 k0_c21_12 k1_c21_12 k2_c21_12 k3_c21_12 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c21_13 : Iv := ⟨(5/16), (11/32), (20377/50000), (9781/20000), (22457/50000), (29079/25000), (21357/20000), (22287/20000), (21/64)⟩
theorem ok_c21_13 : okI P5 I_c21_13 = true := by decide +kernel
theorem w0_c21_13 : (iP1 P5 I_c21_13 T_c21).wf = true := by decide +kernel
theorem k0_c21_13 : check (.cut 2 .leaf .leaf) (iP1 P5 I_c21_13 T_c21) = true := by decide +kernel
theorem w1_c21_13 : (iP2 P5 I_c21_13 T_c21).wf = true := by decide +kernel
theorem k1_c21_13 : check .leaf (iP2 P5 I_c21_13 T_c21) = true := by decide +kernel
theorem w2_c21_13 : (iP3 P5 I_c21_13 T_c21).wf = true := by decide +kernel
theorem k2_c21_13 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P5 I_c21_13 T_c21) = true := by decide +kernel
theorem w3_c21_13 : (iP4 P5 I_c21_13 T_c21).wf = true := by decide +kernel
theorem k3_c21_13 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P5 I_c21_13 T_c21) = true := by decide +kernel
theorem bx_c21_13 {l Y x w1 w2 : ℝ} (M : MsgOk T_c21.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c21_13.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c21_13.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c21 l Y x w1 w2 :=
  int_sound ok_c21_13 w0_c21_13 w1_c21_13 w2_c21_13 w3_c21_13 k0_c21_13 k1_c21_13 k2_c21_13 k3_c21_13 M lo hi Y0 he0 he1 x0 x1 hr hw
end FPL.Disp.Mixed.Window
