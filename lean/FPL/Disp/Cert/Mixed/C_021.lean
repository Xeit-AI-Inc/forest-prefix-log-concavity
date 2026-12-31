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
end FPL.Disp.Mixed.Window
