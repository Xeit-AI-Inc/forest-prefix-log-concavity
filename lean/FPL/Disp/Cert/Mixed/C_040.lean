import FPL.Disp.Mixed.Data

/-!
# 5.6(b) (computation) on [1.61, 2.51], part 040

Kernel checks of cells of the certificate of `FPL/Disp/Mixed/Window.lean`: on each cell four polynomials are positive.

S is claimed, not established.
-/

namespace FPL.Disp.Mixed.Window
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
def I_b34_82 : Iv := ⟨(3/8), (13/32), (23617/50000), (6631/12500), (10037/20000), (24521/25000), (90079/100000), (47/50), (25/64)⟩
theorem ok_b34_82 : okI P9 I_b34_82 = true := by decide +kernel
theorem w0_b34_82 : (iP1 P9 I_b34_82 T_b34).wf = true := by decide +kernel
theorem k0_b34_82 : check (.cut 2 .leaf .leaf) (iP1 P9 I_b34_82 T_b34) = true := by decide +kernel
theorem w1_b34_82 : (iP2 P9 I_b34_82 T_b34).wf = true := by decide +kernel
theorem k1_b34_82 : check .leaf (iP2 P9 I_b34_82 T_b34) = true := by decide +kernel
theorem w2_b34_82 : (iP3 P9 I_b34_82 T_b34).wf = true := by decide +kernel
theorem k2_b34_82 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P9 I_b34_82 T_b34) = true := by decide +kernel
theorem w3_b34_82 : (iP4 P9 I_b34_82 T_b34).wf = true := by decide +kernel
theorem k3_b34_82 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P9 I_b34_82 T_b34) = true := by decide +kernel
theorem bx_b34_82 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P9.lo:ℝ) ≤ l) (hi : l ≤ (P9.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_82.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_82.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_82 w0_b34_82 w1_b34_82 w2_b34_82 w3_b34_82 k0_b34_82 k1_b34_82 k2_b34_82 k3_b34_82 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_83 : Iv := ⟨(3/8), (13/32), (4983/10000), (27851/50000), (5281/10000), (24521/25000), (90079/100000), (47/50), (25/64)⟩
theorem ok_b34_83 : okI P10 I_b34_83 = true := by decide +kernel
theorem w0_b34_83 : (iP1 P10 I_b34_83 T_b34).wf = true := by decide +kernel
theorem k0_b34_83 : check (.cut 2 .leaf .leaf) (iP1 P10 I_b34_83 T_b34) = true := by decide +kernel
theorem w1_b34_83 : (iP2 P10 I_b34_83 T_b34).wf = true := by decide +kernel
theorem k1_b34_83 : check .leaf (iP2 P10 I_b34_83 T_b34) = true := by decide +kernel
theorem w2_b34_83 : (iP3 P10 I_b34_83 T_b34).wf = true := by decide +kernel
theorem k2_b34_83 : check (.cut 2 .leaf .leaf) (iP3 P10 I_b34_83 T_b34) = true := by decide +kernel
theorem w3_b34_83 : (iP4 P10 I_b34_83 T_b34).wf = true := by decide +kernel
theorem k3_b34_83 : check (.cut 2 .leaf .leaf) (iP4 P10 I_b34_83 T_b34) = true := by decide +kernel
theorem bx_b34_83 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P10.lo:ℝ) ≤ l) (hi : l ≤ (P10.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_83.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_83.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_83 w0_b34_83 w1_b34_83 w2_b34_83 w3_b34_83 k0_b34_83 k1_b34_83 k2_b34_83 k3_b34_83 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_84 : Iv := ⟨(13/32), (7/16), (50323/100000), (28083/50000), (6661/12500), (90079/100000), (82669/100000), (2697/3125), (27/64)⟩
theorem ok_b34_84 : okI P9 I_b34_84 = true := by decide +kernel
theorem w0_b34_84 : (iP1 P9 I_b34_84 T_b34).wf = true := by decide +kernel
theorem k0_b34_84 : check .leaf (iP1 P9 I_b34_84 T_b34) = true := by decide +kernel
theorem w1_b34_84 : (iP2 P9 I_b34_84 T_b34).wf = true := by decide +kernel
theorem k1_b34_84 : check .leaf (iP2 P9 I_b34_84 T_b34) = true := by decide +kernel
theorem w2_b34_84 : (iP3 P9 I_b34_84 T_b34).wf = true := by decide +kernel
theorem k2_b34_84 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P9 I_b34_84 T_b34) = true := by decide +kernel
theorem w3_b34_84 : (iP4 P9 I_b34_84 T_b34).wf = true := by decide +kernel
theorem k3_b34_84 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P9 I_b34_84 T_b34) = true := by decide +kernel
theorem bx_b34_84 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P9.lo:ℝ) ≤ l) (hi : l ≤ (P9.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_84.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_84.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_84 w0_b34_84 w1_b34_84 w2_b34_84 w3_b34_84 k0_b34_84 k1_b34_84 k2_b34_84 k3_b34_84 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_85 : Iv := ⟨(13/32), (7/16), (6631/12500), (29467/50000), (14009/25000), (90079/100000), (82669/100000), (2697/3125), (27/64)⟩
theorem ok_b34_85 : okI P10 I_b34_85 = true := by decide +kernel
theorem w0_b34_85 : (iP1 P10 I_b34_85 T_b34).wf = true := by decide +kernel
theorem k0_b34_85 : check .leaf (iP1 P10 I_b34_85 T_b34) = true := by decide +kernel
theorem w1_b34_85 : (iP2 P10 I_b34_85 T_b34).wf = true := by decide +kernel
theorem k1_b34_85 : check .leaf (iP2 P10 I_b34_85 T_b34) = true := by decide +kernel
theorem w2_b34_85 : (iP3 P10 I_b34_85 T_b34).wf = true := by decide +kernel
theorem k2_b34_85 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P10 I_b34_85 T_b34) = true := by decide +kernel
theorem w3_b34_85 : (iP4 P10 I_b34_85 T_b34).wf = true := by decide +kernel
theorem k3_b34_85 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P10 I_b34_85 T_b34) = true := by decide +kernel
theorem bx_b34_85 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P10.lo:ℝ) ≤ l) (hi : l ≤ (P10.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_85.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_85.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_85 w0_b34_85 w1_b34_85 w2_b34_85 w3_b34_85 k0_b34_85 k1_b34_85 k2_b34_85 k3_b34_85 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_86 : Iv := ⟨(3/8), (13/32), (52361/100000), (30403/50000), (28337/50000), (24521/25000), (90079/100000), (47/50), (25/64)⟩
theorem ok_b34_86 : okI P6 I_b34_86 = true := by decide +kernel
theorem w0_b34_86 : (iP1 P6 I_b34_86 T_b34).wf = true := by decide +kernel
theorem k0_b34_86 : check (.cut 2 .leaf .leaf) (iP1 P6 I_b34_86 T_b34) = true := by decide +kernel
theorem w1_b34_86 : (iP2 P6 I_b34_86 T_b34).wf = true := by decide +kernel
theorem k1_b34_86 : check .leaf (iP2 P6 I_b34_86 T_b34) = true := by decide +kernel
theorem w2_b34_86 : (iP3 P6 I_b34_86 T_b34).wf = true := by decide +kernel
theorem k2_b34_86 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P6 I_b34_86 T_b34) = true := by decide +kernel
theorem w3_b34_86 : (iP4 P6 I_b34_86 T_b34).wf = true := by decide +kernel
theorem k3_b34_86 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P6 I_b34_86 T_b34) = true := by decide +kernel
theorem bx_b34_86 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_86.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_86.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_86 w0_b34_86 w1_b34_86 w2_b34_86 w3_b34_86 k0_b34_86 k1_b34_86 k2_b34_86 k3_b34_86 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_87 : Iv := ⟨(13/32), (7/16), (27851/50000), (15407/25000), (5871/10000), (90079/100000), (82669/100000), (2697/3125), (27/64)⟩
theorem ok_b34_87 : okI P7 I_b34_87 = true := by decide +kernel
theorem w0_b34_87 : (iP1 P7 I_b34_87 T_b34).wf = true := by decide +kernel
theorem k0_b34_87 : check .leaf (iP1 P7 I_b34_87 T_b34) = true := by decide +kernel
theorem w1_b34_87 : (iP2 P7 I_b34_87 T_b34).wf = true := by decide +kernel
theorem k1_b34_87 : check .leaf (iP2 P7 I_b34_87 T_b34) = true := by decide +kernel
theorem w2_b34_87 : (iP3 P7 I_b34_87 T_b34).wf = true := by decide +kernel
theorem k2_b34_87 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P7 I_b34_87 T_b34) = true := by decide +kernel
theorem w3_b34_87 : (iP4 P7 I_b34_87 T_b34).wf = true := by decide +kernel
theorem k3_b34_87 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P7 I_b34_87 T_b34) = true := by decide +kernel
theorem bx_b34_87 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P7.lo:ℝ) ≤ l) (hi : l ≤ (P7.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_87.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_87.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_87 w0_b34_87 w1_b34_87 w2_b34_87 w3_b34_87 k0_b34_87 k1_b34_87 k2_b34_87 k3_b34_87 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_88 : Iv := ⟨(13/32), (7/16), (29143/50000), (257/400), (30657/50000), (90079/100000), (82669/100000), (2697/3125), (27/64)⟩
theorem ok_b34_88 : okI P8 I_b34_88 = true := by decide +kernel
theorem w0_b34_88 : (iP1 P8 I_b34_88 T_b34).wf = true := by decide +kernel
theorem k0_b34_88 : check .leaf (iP1 P8 I_b34_88 T_b34) = true := by decide +kernel
theorem w1_b34_88 : (iP2 P8 I_b34_88 T_b34).wf = true := by decide +kernel
theorem k1_b34_88 : check .leaf (iP2 P8 I_b34_88 T_b34) = true := by decide +kernel
theorem w2_b34_88 : (iP3 P8 I_b34_88 T_b34).wf = true := by decide +kernel
theorem k2_b34_88 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P8 I_b34_88 T_b34) = true := by decide +kernel
theorem w3_b34_88 : (iP4 P8 I_b34_88 T_b34).wf = true := by decide +kernel
theorem k3_b34_88 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P8 I_b34_88 T_b34) = true := by decide +kernel
theorem bx_b34_88 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_88.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_88.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_88 w0_b34_88 w1_b34_88 w2_b34_88 w3_b34_88 k0_b34_88 k1_b34_88 k2_b34_88 k3_b34_88 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_89 : Iv := ⟨(7/16), (15/32), (53319/100000), (59189/100000), (56299/100000), (82669/100000), (75769/100000), (39579/50000), (29/64)⟩
theorem ok_b34_89 : okI P9 I_b34_89 = true := by decide +kernel
theorem w0_b34_89 : (iP1 P9 I_b34_89 T_b34).wf = true := by decide +kernel
theorem k0_b34_89 : check .leaf (iP1 P9 I_b34_89 T_b34) = true := by decide +kernel
theorem w1_b34_89 : (iP2 P9 I_b34_89 T_b34).wf = true := by decide +kernel
theorem k1_b34_89 : check .leaf (iP2 P9 I_b34_89 T_b34) = true := by decide +kernel
theorem w2_b34_89 : (iP3 P9 I_b34_89 T_b34).wf = true := by decide +kernel
theorem k2_b34_89 : check (.cut 2 .leaf .leaf) (iP3 P9 I_b34_89 T_b34) = true := by decide +kernel
theorem w3_b34_89 : (iP4 P9 I_b34_89 T_b34).wf = true := by decide +kernel
theorem k3_b34_89 : check (.cut 2 .leaf .leaf) (iP4 P9 I_b34_89 T_b34) = true := by decide +kernel
theorem bx_b34_89 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P9.lo:ℝ) ≤ l) (hi : l ≤ (P9.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_89.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_89.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_89 w0_b34_89 w1_b34_89 w2_b34_89 w3_b34_89 k0_b34_89 k1_b34_89 k2_b34_89 k3_b34_89 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_90 : Iv := ⟨(7/16), (15/32), (28083/50000), (12413/20000), (59161/100000), (82669/100000), (75769/100000), (39579/50000), (29/64)⟩
theorem ok_b34_90 : okI P10 I_b34_90 = true := by decide +kernel
theorem w0_b34_90 : (iP1 P10 I_b34_90 T_b34).wf = true := by decide +kernel
theorem k0_b34_90 : check .leaf (iP1 P10 I_b34_90 T_b34) = true := by decide +kernel
theorem w1_b34_90 : (iP2 P10 I_b34_90 T_b34).wf = true := by decide +kernel
theorem k1_b34_90 : check .leaf (iP2 P10 I_b34_90 T_b34) = true := by decide +kernel
theorem w2_b34_90 : (iP3 P10 I_b34_90 T_b34).wf = true := by decide +kernel
theorem k2_b34_90 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P10 I_b34_90 T_b34) = true := by decide +kernel
theorem w3_b34_90 : (iP4 P10 I_b34_90 T_b34).wf = true := by decide +kernel
theorem k3_b34_90 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P10 I_b34_90 T_b34) = true := by decide +kernel
theorem bx_b34_90 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P10.lo:ℝ) ≤ l) (hi : l ≤ (P10.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_90.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_90.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_90 w0_b34_90 w1_b34_90 w2_b34_90 w3_b34_90 k0_b34_90 k1_b34_90 k2_b34_90 k3_b34_90 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_91 : Iv := ⟨(15/32), (1/2), (14057/25000), (32551/50000), (12153/20000), (75769/100000), (13863/20000), (72489/100000), (31/64)⟩
theorem ok_b34_91 : okI P5 I_b34_91 = true := by decide +kernel
theorem w0_b34_91 : (iP1 P5 I_b34_91 T_b34).wf = true := by decide +kernel
theorem k0_b34_91 : check .leaf (iP1 P5 I_b34_91 T_b34) = true := by decide +kernel
theorem w1_b34_91 : (iP2 P5 I_b34_91 T_b34).wf = true := by decide +kernel
theorem k1_b34_91 : check .leaf (iP2 P5 I_b34_91 T_b34) = true := by decide +kernel
theorem w2_b34_91 : (iP3 P5 I_b34_91 T_b34).wf = true := by decide +kernel
theorem k2_b34_91 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P5 I_b34_91 T_b34) = true := by decide +kernel
theorem w3_b34_91 : (iP4 P5 I_b34_91 T_b34).wf = true := by decide +kernel
theorem k3_b34_91 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P5 I_b34_91 T_b34) = true := by decide +kernel
theorem bx_b34_91 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_91.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_91.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_91 w0_b34_91 w1_b34_91 w2_b34_91 w3_b34_91 k0_b34_91 k1_b34_91 k2_b34_91 k3_b34_91 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_92 : Iv := ⟨(7/16), (15/32), (29467/50000), (64861/100000), (61943/100000), (82669/100000), (75769/100000), (39579/50000), (29/64)⟩
theorem ok_b34_92 : okI P7 I_b34_92 = true := by decide +kernel
theorem w0_b34_92 : (iP1 P7 I_b34_92 T_b34).wf = true := by decide +kernel
theorem k0_b34_92 : check .leaf (iP1 P7 I_b34_92 T_b34) = true := by decide +kernel
theorem w1_b34_92 : (iP2 P7 I_b34_92 T_b34).wf = true := by decide +kernel
theorem k1_b34_92 : check .leaf (iP2 P7 I_b34_92 T_b34) = true := by decide +kernel
theorem w2_b34_92 : (iP3 P7 I_b34_92 T_b34).wf = true := by decide +kernel
theorem k2_b34_92 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P7 I_b34_92 T_b34) = true := by decide +kernel
theorem w3_b34_92 : (iP4 P7 I_b34_92 T_b34).wf = true := by decide +kernel
theorem k3_b34_92 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P7 I_b34_92 T_b34) = true := by decide +kernel
theorem bx_b34_92 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P7.lo:ℝ) ≤ l) (hi : l ≤ (P7.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_92.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_92.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_92 w0_b34_92 w1_b34_92 w2_b34_92 w3_b34_92 k0_b34_92 k1_b34_92 k2_b34_92 k3_b34_92 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_93 : Iv := ⟨(7/16), (15/32), (15407/25000), (3379/5000), (1293/2000), (82669/100000), (75769/100000), (39579/50000), (29/64)⟩
theorem ok_b34_93 : okI P8 I_b34_93 = true := by decide +kernel
theorem w0_b34_93 : (iP1 P8 I_b34_93 T_b34).wf = true := by decide +kernel
theorem k0_b34_93 : check .leaf (iP1 P8 I_b34_93 T_b34) = true := by decide +kernel
theorem w1_b34_93 : (iP2 P8 I_b34_93 T_b34).wf = true := by decide +kernel
theorem k1_b34_93 : check .leaf (iP2 P8 I_b34_93 T_b34) = true := by decide +kernel
theorem w2_b34_93 : (iP3 P8 I_b34_93 T_b34).wf = true := by decide +kernel
theorem k2_b34_93 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P8 I_b34_93 T_b34) = true := by decide +kernel
theorem w3_b34_93 : (iP4 P8 I_b34_93 T_b34).wf = true := by decide +kernel
theorem k3_b34_93 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P8 I_b34_93 T_b34) = true := by decide +kernel
theorem bx_b34_93 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_93.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_93.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_93 w0_b34_93 w1_b34_93 w2_b34_93 w3_b34_93 k0_b34_93 k1_b34_93 k2_b34_93 k3_b34_93 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_94 : Iv := ⟨(15/32), (1/2), (12413/20000), (70803/100000), (66531/100000), (75769/100000), (13863/20000), (72489/100000), (31/64)⟩
theorem ok_b34_94 : okI P6 I_b34_94 = true := by decide +kernel
theorem w0_b34_94 : (iP1 P6 I_b34_94 T_b34).wf = true := by decide +kernel
theorem k0_b34_94 : check .leaf (iP1 P6 I_b34_94 T_b34) = true := by decide +kernel
theorem w1_b34_94 : (iP2 P6 I_b34_94 T_b34).wf = true := by decide +kernel
theorem k1_b34_94 : check .leaf (iP2 P6 I_b34_94 T_b34) = true := by decide +kernel
theorem w2_b34_94 : (iP3 P6 I_b34_94 T_b34).wf = true := by decide +kernel
theorem k2_b34_94 : check (.cut 2 .leaf .leaf) (iP3 P6 I_b34_94 T_b34) = true := by decide +kernel
theorem w3_b34_94 : (iP4 P6 I_b34_94 T_b34).wf = true := by decide +kernel
theorem k3_b34_94 : check (.cut 2 .leaf .leaf) (iP4 P6 I_b34_94 T_b34) = true := by decide +kernel
theorem bx_b34_94 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_94.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_94.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_94 w0_b34_94 w1_b34_94 w2_b34_94 w3_b34_94 k0_b34_94 k1_b34_94 k2_b34_94 k3_b34_94 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_95 : Iv := ⟨(3/8), (13/32), (28619/50000), (32831/50000), (3077/5000), (24521/25000), (90079/100000), (47/50), (25/64)⟩
theorem ok_b34_95 : okI P3 I_b34_95 = true := by decide +kernel
theorem w0_b34_95 : (iP1 P3 I_b34_95 T_b34).wf = true := by decide +kernel
theorem k0_b34_95 : check (.cut 2 .leaf .leaf) (iP1 P3 I_b34_95 T_b34) = true := by decide +kernel
theorem w1_b34_95 : (iP2 P3 I_b34_95 T_b34).wf = true := by decide +kernel
theorem k1_b34_95 : check (.cut 2 .leaf .leaf) (iP2 P3 I_b34_95 T_b34) = true := by decide +kernel
theorem w2_b34_95 : (iP3 P3 I_b34_95 T_b34).wf = true := by decide +kernel
theorem k2_b34_95 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P3 I_b34_95 T_b34) = true := by decide +kernel
theorem w3_b34_95 : (iP4 P3 I_b34_95 T_b34).wf = true := by decide +kernel
theorem k3_b34_95 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P3 I_b34_95 T_b34) = true := by decide +kernel
theorem bx_b34_95 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_95.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_95.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_95 w0_b34_95 w1_b34_95 w2_b34_95 w3_b34_95 k0_b34_95 k1_b34_95 k2_b34_95 k3_b34_95 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_96 : Iv := ⟨(13/32), (7/16), (30403/50000), (34649/50000), (8143/12500), (90079/100000), (82669/100000), (2697/3125), (27/64)⟩
theorem ok_b34_96 : okI P3 I_b34_96 = true := by decide +kernel
theorem w0_b34_96 : (iP1 P3 I_b34_96 T_b34).wf = true := by decide +kernel
theorem k0_b34_96 : check (.cut 2 .leaf .leaf) (iP1 P3 I_b34_96 T_b34) = true := by decide +kernel
theorem w1_b34_96 : (iP2 P3 I_b34_96 T_b34).wf = true := by decide +kernel
theorem k1_b34_96 : check .leaf (iP2 P3 I_b34_96 T_b34) = true := by decide +kernel
theorem w2_b34_96 : (iP3 P3 I_b34_96 T_b34).wf = true := by decide +kernel
theorem k2_b34_96 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P3 I_b34_96 T_b34) = true := by decide +kernel
theorem w3_b34_96 : (iP4 P3 I_b34_96 T_b34).wf = true := by decide +kernel
theorem k3_b34_96 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P3 I_b34_96 T_b34) = true := by decide +kernel
theorem bx_b34_96 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_96.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_96.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_96 w0_b34_96 w1_b34_96 w2_b34_96 w3_b34_96 k0_b34_96 k1_b34_96 k2_b34_96 k3_b34_96 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_97 : Iv := ⟨(3/8), (7/16), (61889/100000), (9263/12500), (8523/12500), (24521/25000), (82669/100000), (45039/50000), (13/32)⟩
theorem ok_b34_97 : okI P4 I_b34_97 = true := by decide +kernel
theorem w0_b34_97 : (iP1 P4 I_b34_97 T_b34).wf = true := by decide +kernel
theorem k0_b34_97 : check (.cut 2 .leaf .leaf) (iP1 P4 I_b34_97 T_b34) = true := by decide +kernel
theorem w1_b34_97 : (iP2 P4 I_b34_97 T_b34).wf = true := by decide +kernel
theorem k1_b34_97 : check (.cut 2 .leaf .leaf) (iP2 P4 I_b34_97 T_b34) = true := by decide +kernel
theorem w2_b34_97 : (iP3 P4 I_b34_97 T_b34).wf = true := by decide +kernel
theorem k2_b34_97 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P4 I_b34_97 T_b34) = true := by decide +kernel
theorem w3_b34_97 : (iP4 P4 I_b34_97 T_b34).wf = true := by decide +kernel
theorem k3_b34_97 : check (.cut 2 .leaf .leaf) (iP4 P4 I_b34_97 T_b34) = true := by decide +kernel
theorem bx_b34_97 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_97.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_97.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_97 w0_b34_97 w1_b34_97 w2_b34_97 w3_b34_97 k0_b34_97 k1_b34_97 k2_b34_97 k3_b34_97 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_98 : Iv := ⟨(7/16), (15/32), (257/400), (72807/100000), (34311/50000), (82669/100000), (75769/100000), (39579/50000), (29/64)⟩
theorem ok_b34_98 : okI P3 I_b34_98 = true := by decide +kernel
theorem w0_b34_98 : (iP1 P3 I_b34_98 T_b34).wf = true := by decide +kernel
theorem k0_b34_98 : check .leaf (iP1 P3 I_b34_98 T_b34) = true := by decide +kernel
theorem w1_b34_98 : (iP2 P3 I_b34_98 T_b34).wf = true := by decide +kernel
theorem k1_b34_98 : check .leaf (iP2 P3 I_b34_98 T_b34) = true := by decide +kernel
theorem w2_b34_98 : (iP3 P3 I_b34_98 T_b34).wf = true := by decide +kernel
theorem k2_b34_98 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P3 I_b34_98 T_b34) = true := by decide +kernel
theorem w3_b34_98 : (iP4 P3 I_b34_98 T_b34).wf = true := by decide +kernel
theorem k3_b34_98 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P3 I_b34_98 T_b34) = true := by decide +kernel
theorem bx_b34_98 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_98.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_98.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_98 w0_b34_98 w1_b34_98 w2_b34_98 w3_b34_98 k0_b34_98 k1_b34_98 k2_b34_98 k3_b34_98 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_99 : Iv := ⟨(15/32), (1/2), (3379/5000), (76197/100000), (71983/100000), (75769/100000), (13863/20000), (72489/100000), (31/64)⟩
theorem ok_b34_99 : okI P3 I_b34_99 = true := by decide +kernel
theorem w0_b34_99 : (iP1 P3 I_b34_99 T_b34).wf = true := by decide +kernel
theorem k0_b34_99 : check .leaf (iP1 P3 I_b34_99 T_b34) = true := by decide +kernel
theorem w1_b34_99 : (iP2 P3 I_b34_99 T_b34).wf = true := by decide +kernel
theorem k1_b34_99 : check .leaf (iP2 P3 I_b34_99 T_b34) = true := by decide +kernel
theorem w2_b34_99 : (iP3 P3 I_b34_99 T_b34).wf = true := by decide +kernel
theorem k2_b34_99 : check (.cut 2 .leaf .leaf) (iP3 P3 I_b34_99 T_b34) = true := by decide +kernel
theorem w3_b34_99 : (iP4 P3 I_b34_99 T_b34).wf = true := by decide +kernel
theorem k3_b34_99 : check (.cut 2 .leaf .leaf) (iP4 P3 I_b34_99 T_b34) = true := by decide +kernel
theorem bx_b34_99 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_99.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_99.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_99 w0_b34_99 w1_b34_99 w2_b34_99 w3_b34_99 k0_b34_99 k1_b34_99 k2_b34_99 k3_b34_99 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_100 : Iv := ⟨(7/16), (1/2), (34649/50000), (40657/50000), (2359/3125), (82669/100000), (13863/20000), (9471/12500), (15/32)⟩
theorem ok_b34_100 : okI P4 I_b34_100 = true := by decide +kernel
theorem w0_b34_100 : (iP1 P4 I_b34_100 T_b34).wf = true := by decide +kernel
theorem k0_b34_100 : check (.cut 2 .leaf .leaf) (iP1 P4 I_b34_100 T_b34) = true := by decide +kernel
theorem w1_b34_100 : (iP2 P4 I_b34_100 T_b34).wf = true := by decide +kernel
theorem k1_b34_100 : check .leaf (iP2 P4 I_b34_100 T_b34) = true := by decide +kernel
theorem w2_b34_100 : (iP3 P4 I_b34_100 T_b34).wf = true := by decide +kernel
theorem k2_b34_100 : check (.cut 2 .leaf .leaf) (iP3 P4 I_b34_100 T_b34) = true := by decide +kernel
theorem w3_b34_100 : (iP4 P4 I_b34_100 T_b34).wf = true := by decide +kernel
theorem k3_b34_100 : check (.cut 2 .leaf .leaf) (iP4 P4 I_b34_100 T_b34) = true := by decide +kernel
theorem bx_b34_100 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_100.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_100.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_100 w0_b34_100 w1_b34_100 w2_b34_100 w3_b34_100 k0_b34_100 k1_b34_100 k2_b34_100 k3_b34_100 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_101 : Iv := ⟨(1/2), (9/16), (11811/20000), (70911/100000), (1629/2500), (13863/20000), (57537/100000), (15813/25000), (17/32)⟩
theorem ok_b34_101 : okI P5 I_b34_101 = true := by decide +kernel
theorem w0_b34_101 : (iP1 P5 I_b34_101 T_b34).wf = true := by decide +kernel
theorem k0_b34_101 : check .leaf (iP1 P5 I_b34_101 T_b34) = true := by decide +kernel
theorem w1_b34_101 : (iP2 P5 I_b34_101 T_b34).wf = true := by decide +kernel
theorem k1_b34_101 : check .leaf (iP2 P5 I_b34_101 T_b34) = true := by decide +kernel
theorem w2_b34_101 : (iP3 P5 I_b34_101 T_b34).wf = true := by decide +kernel
theorem k2_b34_101 : check (.cut 2 .leaf .leaf) (iP3 P5 I_b34_101 T_b34) = true := by decide +kernel
theorem w3_b34_101 : (iP4 P5 I_b34_101 T_b34).wf = true := by decide +kernel
theorem k3_b34_101 : check (.cut 2 .leaf .leaf) (iP4 P5 I_b34_101 T_b34) = true := by decide +kernel
theorem bx_b34_101 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_101.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_101.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_101 w0_b34_101 w1_b34_101 w2_b34_101 w3_b34_101 k0_b34_101 k1_b34_101 k2_b34_101 k3_b34_101 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_102 : Iv := ⟨(9/16), (5/8), (403/625), (76401/100000), (70619/100000), (57537/100000), (47001/100000), (52129/100000), (19/32)⟩
theorem ok_b34_102 : okI P5 I_b34_102 = true := by decide +kernel
theorem w0_b34_102 : (iP1 P5 I_b34_102 T_b34).wf = true := by decide +kernel
theorem k0_b34_102 : check .leaf (iP1 P5 I_b34_102 T_b34) = true := by decide +kernel
theorem w1_b34_102 : (iP2 P5 I_b34_102 T_b34).wf = true := by decide +kernel
theorem k1_b34_102 : check .leaf (iP2 P5 I_b34_102 T_b34) = true := by decide +kernel
theorem w2_b34_102 : (iP3 P5 I_b34_102 T_b34).wf = true := by decide +kernel
theorem k2_b34_102 : check .leaf (iP3 P5 I_b34_102 T_b34) = true := by decide +kernel
theorem w3_b34_102 : (iP4 P5 I_b34_102 T_b34).wf = true := by decide +kernel
theorem k3_b34_102 : check .leaf (iP4 P5 I_b34_102 T_b34) = true := by decide +kernel
theorem bx_b34_102 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_102.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_102.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_102 w0_b34_102 w1_b34_102 w2_b34_102 w3_b34_102 k0_b34_102 k1_b34_102 k2_b34_102 k3_b34_102 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_103 : Iv := ⟨(1/2), (5/8), (32551/50000), (16549/20000), (74313/100000), (13863/20000), (47001/100000), (1798/3125), (9/16)⟩
theorem ok_b34_103 : okI P6 I_b34_103 = true := by decide +kernel
theorem w0_b34_103 : (iP1 P6 I_b34_103 T_b34).wf = true := by decide +kernel
theorem k0_b34_103 : check .leaf (iP1 P6 I_b34_103 T_b34) = true := by decide +kernel
theorem w1_b34_103 : (iP2 P6 I_b34_103 T_b34).wf = true := by decide +kernel
theorem k1_b34_103 : check .leaf (iP2 P6 I_b34_103 T_b34) = true := by decide +kernel
theorem w2_b34_103 : (iP3 P6 I_b34_103 T_b34).wf = true := by decide +kernel
theorem k2_b34_103 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P6 I_b34_103 T_b34) = true := by decide +kernel
theorem w3_b34_103 : (iP4 P6 I_b34_103 T_b34).wf = true := by decide +kernel
theorem k3_b34_103 : check (.cut 2 .leaf .leaf) (iP4 P6 I_b34_103 T_b34) = true := by decide +kernel
theorem bx_b34_103 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_103.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_103.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_103 w0_b34_103 w1_b34_103 w2_b34_103 w3_b34_103 k0_b34_103 k1_b34_103 k2_b34_103 k3_b34_103 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_104 : Iv := ⟨(1/2), (5/8), (70803/100000), (94341/100000), (2602/3125), (13863/20000), (47001/100000), (1798/3125), (9/16)⟩
theorem ok_b34_104 : okI P2 I_b34_104 = true := by decide +kernel
theorem w0_b34_104 : (iP1 P2 I_b34_104 T_b34).wf = true := by decide +kernel
theorem k0_b34_104 : check .leaf (iP1 P2 I_b34_104 T_b34) = true := by decide +kernel
theorem w1_b34_104 : (iP2 P2 I_b34_104 T_b34).wf = true := by decide +kernel
theorem k1_b34_104 : check .leaf (iP2 P2 I_b34_104 T_b34) = true := by decide +kernel
theorem w2_b34_104 : (iP3 P2 I_b34_104 T_b34).wf = true := by decide +kernel
theorem k2_b34_104 : check (.cut 2 .leaf .leaf) (iP3 P2 I_b34_104 T_b34) = true := by decide +kernel
theorem w3_b34_104 : (iP4 P2 I_b34_104 T_b34).wf = true := by decide +kernel
theorem k3_b34_104 : check .leaf (iP4 P2 I_b34_104 T_b34) = true := by decide +kernel
theorem bx_b34_104 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_104.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_104.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_104 w0_b34_104 w1_b34_104 w2_b34_104 w3_b34_104 k0_b34_104 k1_b34_104 k2_b34_104 k3_b34_104 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_105 : Iv := ⟨(5/8), (3/4), (34813/50000), (21173/20000), (4469/5000), (47001/100000), (28769/100000), (37469/100000), (11/16)⟩
theorem ok_b34_105 : okI P0 I_b34_105 = true := by decide +kernel
theorem w0_b34_105 : (iP1 P0 I_b34_105 T_b34).wf = true := by decide +kernel
theorem k0_b34_105 : check .leaf (iP1 P0 I_b34_105 T_b34) = true := by decide +kernel
theorem w1_b34_105 : (iP2 P0 I_b34_105 T_b34).wf = true := by decide +kernel
theorem k1_b34_105 : check .leaf (iP2 P0 I_b34_105 T_b34) = true := by decide +kernel
theorem w2_b34_105 : (iP3 P0 I_b34_105 T_b34).wf = true := by decide +kernel
theorem k2_b34_105 : check .leaf (iP3 P0 I_b34_105 T_b34) = true := by decide +kernel
theorem w3_b34_105 : (iP4 P0 I_b34_105 T_b34).wf = true := by decide +kernel
theorem k3_b34_105 : check .leaf (iP4 P0 I_b34_105 T_b34) = true := by decide +kernel
theorem bx_b34_105 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_105.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_105.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_105 w0_b34_105 w1_b34_105 w2_b34_105 w3_b34_105 k0_b34_105 k1_b34_105 k2_b34_105 k3_b34_105 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_106 : Iv := ⟨(3/4), (7/8), (15837/20000), (116197/100000), (19879/20000), (28769/100000), (6677/50000), (20763/100000), (13/16)⟩
theorem ok_b34_106 : okI P0 I_b34_106 = true := by decide +kernel
theorem w0_b34_106 : (iP1 P0 I_b34_106 T_b34).wf = true := by decide +kernel
theorem k0_b34_106 : check .leaf (iP1 P0 I_b34_106 T_b34) = true := by decide +kernel
theorem w1_b34_106 : (iP2 P0 I_b34_106 T_b34).wf = true := by decide +kernel
theorem k1_b34_106 : check .leaf (iP2 P0 I_b34_106 T_b34) = true := by decide +kernel
theorem w2_b34_106 : (iP3 P0 I_b34_106 T_b34).wf = true := by decide +kernel
theorem k2_b34_106 : check .leaf (iP3 P0 I_b34_106 T_b34) = true := by decide +kernel
theorem w3_b34_106 : (iP4 P0 I_b34_106 T_b34).wf = true := by decide +kernel
theorem k3_b34_106 : check .leaf (iP4 P0 I_b34_106 T_b34) = true := by decide +kernel
theorem bx_b34_106 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_106.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_106.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_106 w0_b34_106 w1_b34_106 w2_b34_106 w3_b34_106 k0_b34_106 k1_b34_106 k2_b34_106 k3_b34_106 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_107 : Iv := ⟨(7/8), (1), (8791/10000), (125561/100000), (108499/100000), (6677/50000), (0), (0), (1)⟩
theorem ok_b34_107 : okI P0 I_b34_107 = true := by decide +kernel
theorem w0_b34_107 : (iP1 P0 I_b34_107 T_b34).wf = true := by decide +kernel
theorem k0_b34_107 : check .leaf (iP1 P0 I_b34_107 T_b34) = true := by decide +kernel
theorem w1_b34_107 : (iP2 P0 I_b34_107 T_b34).wf = true := by decide +kernel
theorem k1_b34_107 : check .leaf (iP2 P0 I_b34_107 T_b34) = true := by decide +kernel
theorem w2_b34_107 : (iP3 P0 I_b34_107 T_b34).wf = true := by decide +kernel
theorem k2_b34_107 : check .leaf (iP3 P0 I_b34_107 T_b34) = true := by decide +kernel
theorem w3_b34_107 : (iP4 P0 I_b34_107 T_b34).wf = true := by decide +kernel
theorem k3_b34_107 : check .leaf (iP4 P0 I_b34_107 T_b34) = true := by decide +kernel
theorem bx_b34_107 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_107.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_107.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_107 w0_b34_107 w1_b34_107 w2_b34_107 w3_b34_107 k0_b34_107 k1_b34_107 k2_b34_107 k3_b34_107 M lo hi Y0 he0 he1 x0 x1 hr hw
end FPL.Disp.Mixed.Window
