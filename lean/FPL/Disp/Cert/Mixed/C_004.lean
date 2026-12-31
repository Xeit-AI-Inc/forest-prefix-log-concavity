import FPL.Disp.Mixed.Data

/-!
# 5.6(b) (computation) on [1.61, 2.51], part 004

Kernel checks of cells of the certificate of `FPL/Disp/Mixed/Window.lean`: on each cell four polynomials are positive.

S is claimed, not established.
-/

namespace FPL.Disp.Mixed.Window
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
def I_c1a_76 : Iv := ⟨(17/64), (9/32), (12319/25000), (53411/100000), (25683/50000), (16571/12500), (31713/25000), (32417/25000), (35/128)⟩
theorem ok_c1a_76 : okI P14 I_c1a_76 = true := by decide +kernel
theorem w0_c1a_76 : (iP1 P14 I_c1a_76 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_76 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P14 I_c1a_76 T_c1a) = true := by decide +kernel
theorem w1_c1a_76 : (iP2 P14 I_c1a_76 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_76 : check (.cut 2 .leaf .leaf) (iP2 P14 I_c1a_76 T_c1a) = true := by decide +kernel
theorem w2_c1a_76 : (iP3 P14 I_c1a_76 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_76 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P14 I_c1a_76 T_c1a) = true := by decide +kernel
theorem w3_c1a_76 : (iP4 P14 I_c1a_76 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_76 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P14 I_c1a_76 T_c1a) = true := by decide +kernel
theorem bx_c1a_76 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P14.lo:ℝ) ≤ l) (hi : l ≤ (P14.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_76.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_76.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_76 w0_c1a_76 w1_c1a_76 w2_c1a_76 w3_c1a_76 k0_c1a_76 k1_c1a_76 k2_c1a_76 k3_c1a_76 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_77 : Iv := ⟨(9/32), (19/64), (22851/50000), (49771/100000), (47759/100000), (31713/25000), (24289/20000), (124111/100000), (37/128)⟩
theorem ok_c1a_77 : okI P11 I_c1a_77 = true := by decide +kernel
theorem w0_c1a_77 : (iP1 P11 I_c1a_77 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_77 : check (.cut 2 .leaf .leaf) (iP1 P11 I_c1a_77 T_c1a) = true := by decide +kernel
theorem w1_c1a_77 : (iP2 P11 I_c1a_77 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_77 : check (.cut 2 .leaf .leaf) (iP2 P11 I_c1a_77 T_c1a) = true := by decide +kernel
theorem w2_c1a_77 : (iP3 P11 I_c1a_77 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_77 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP3 P11 I_c1a_77 T_c1a) = true := by decide +kernel
theorem w3_c1a_77 : (iP4 P11 I_c1a_77 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_77 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP4 P11 I_c1a_77 T_c1a) = true := by decide +kernel
theorem bx_c1a_77 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_77.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_77.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_77 w0_c1a_77 w1_c1a_77 w2_c1a_77 w3_c1a_77 k0_c1a_77 k1_c1a_77 k2_c1a_77 k3_c1a_77 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_78 : Iv := ⟨(9/32), (19/64), (23843/50000), (51781/100000), (12439/25000), (31713/25000), (24289/20000), (124111/100000), (37/128)⟩
theorem ok_c1a_78 : okI P12 I_c1a_78 = true := by decide +kernel
theorem w0_c1a_78 : (iP1 P12 I_c1a_78 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_78 : check (.cut 2 .leaf .leaf) (iP1 P12 I_c1a_78 T_c1a) = true := by decide +kernel
theorem w1_c1a_78 : (iP2 P12 I_c1a_78 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_78 : check (.cut 2 .leaf .leaf) (iP2 P12 I_c1a_78 T_c1a) = true := by decide +kernel
theorem w2_c1a_78 : (iP3 P12 I_c1a_78 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_78 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP3 P12 I_c1a_78 T_c1a) = true := by decide +kernel
theorem w3_c1a_78 : (iP4 P12 I_c1a_78 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_78 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP4 P12 I_c1a_78 T_c1a) = true := by decide +kernel
theorem bx_c1a_78 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P12.lo:ℝ) ≤ l) (hi : l ≤ (P12.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_78.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_78.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_78 w0_c1a_78 w1_c1a_78 w2_c1a_78 w3_c1a_78 k0_c1a_78 k1_c1a_78 k2_c1a_78 k3_c1a_78 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_79 : Iv := ⟨(19/64), (5/16), (1193/2500), (25907/50000), (49789/100000), (24289/20000), (29079/25000), (59423/50000), (39/128)⟩
theorem ok_c1a_79 : okI P11 I_c1a_79 = true := by decide +kernel
theorem w0_c1a_79 : (iP1 P11 I_c1a_79 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_79 : check (.cut 2 .leaf .leaf) (iP1 P11 I_c1a_79 T_c1a) = true := by decide +kernel
theorem w1_c1a_79 : (iP2 P11 I_c1a_79 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_79 : check (.cut 2 .leaf .leaf) (iP2 P11 I_c1a_79 T_c1a) = true := by decide +kernel
theorem w2_c1a_79 : (iP3 P11 I_c1a_79 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_79 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP3 P11 I_c1a_79 T_c1a) = true := by decide +kernel
theorem w3_c1a_79 : (iP4 P11 I_c1a_79 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_79 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP4 P11 I_c1a_79 T_c1a) = true := by decide +kernel
theorem bx_c1a_79 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_79.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_79.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_79 w0_c1a_79 w1_c1a_79 w2_c1a_79 w3_c1a_79 k0_c1a_79 k1_c1a_79 k2_c1a_79 k3_c1a_79 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_80 : Iv := ⟨(19/64), (5/16), (49771/100000), (26943/50000), (51851/100000), (24289/20000), (29079/25000), (59423/50000), (39/128)⟩
theorem ok_c1a_80 : okI P12 I_c1a_80 = true := by decide +kernel
theorem w0_c1a_80 : (iP1 P12 I_c1a_80 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_80 : check (.cut 2 .leaf .leaf) (iP1 P12 I_c1a_80 T_c1a) = true := by decide +kernel
theorem w1_c1a_80 : (iP2 P12 I_c1a_80 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_80 : check (.cut 2 .leaf .leaf) (iP2 P12 I_c1a_80 T_c1a) = true := by decide +kernel
theorem w2_c1a_80 : (iP3 P12 I_c1a_80 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_80 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP3 P12 I_c1a_80 T_c1a) = true := by decide +kernel
theorem w3_c1a_80 : (iP4 P12 I_c1a_80 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_80 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP4 P12 I_c1a_80 T_c1a) = true := by decide +kernel
theorem bx_c1a_80 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P12.lo:ℝ) ≤ l) (hi : l ≤ (P12.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_80.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_80.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_80 w0_c1a_80 w1_c1a_80 w2_c1a_80 w3_c1a_80 k0_c1a_80 k1_c1a_80 k2_c1a_80 k3_c1a_80 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_81 : Iv := ⟨(9/32), (19/64), (49631/100000), (53751/100000), (25857/50000), (31713/25000), (24289/20000), (124111/100000), (37/128)⟩
theorem ok_c1a_81 : okI P13 I_c1a_81 = true := by decide +kernel
theorem w0_c1a_81 : (iP1 P13 I_c1a_81 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_81 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P13 I_c1a_81 T_c1a) = true := by decide +kernel
theorem w1_c1a_81 : (iP2 P13 I_c1a_81 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_81 : check (.cut 2 .leaf .leaf) (iP2 P13 I_c1a_81 T_c1a) = true := by decide +kernel
theorem w2_c1a_81 : (iP3 P13 I_c1a_81 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_81 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) (.cut 2 .leaf .leaf)) (iP3 P13 I_c1a_81 T_c1a) = true := by decide +kernel
theorem w3_c1a_81 : (iP4 P13 I_c1a_81 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_81 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf .leaf)) (iP4 P13 I_c1a_81 T_c1a) = true := by decide +kernel
theorem bx_c1a_81 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P13.lo:ℝ) ≤ l) (hi : l ≤ (P13.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_81.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_81.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_81 w0_c1a_81 w1_c1a_81 w2_c1a_81 w3_c1a_81 k0_c1a_81 k1_c1a_81 k2_c1a_81 k3_c1a_81 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_82 : Iv := ⟨(9/32), (19/64), (51539/100000), (13921/25000), (26817/50000), (31713/25000), (24289/20000), (124111/100000), (37/128)⟩
theorem ok_c1a_82 : okI P14 I_c1a_82 = true := by decide +kernel
theorem w0_c1a_82 : (iP1 P14 I_c1a_82 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_82 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P14 I_c1a_82 T_c1a) = true := by decide +kernel
theorem w1_c1a_82 : (iP2 P14 I_c1a_82 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_82 : check (.cut 2 .leaf .leaf) (iP2 P14 I_c1a_82 T_c1a) = true := by decide +kernel
theorem w2_c1a_82 : (iP3 P14 I_c1a_82 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_82 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P14 I_c1a_82 T_c1a) = true := by decide +kernel
theorem w3_c1a_82 : (iP4 P14 I_c1a_82 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_82 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P14 I_c1a_82 T_c1a) = true := by decide +kernel
theorem bx_c1a_82 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P14.lo:ℝ) ≤ l) (hi : l ≤ (P14.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_82.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_82.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_82 w0_c1a_82 w1_c1a_82 w2_c1a_82 w3_c1a_82 k0_c1a_82 k1_c1a_82 k2_c1a_82 k3_c1a_82 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_83 : Iv := ⟨(19/64), (5/16), (51781/100000), (13979/25000), (53871/100000), (24289/20000), (29079/25000), (59423/50000), (39/128)⟩
theorem ok_c1a_83 : okI P13 I_c1a_83 = true := by decide +kernel
theorem w0_c1a_83 : (iP1 P13 I_c1a_83 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_83 : check (.cut 2 .leaf .leaf) (iP1 P13 I_c1a_83 T_c1a) = true := by decide +kernel
theorem w1_c1a_83 : (iP2 P13 I_c1a_83 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_83 : check (.cut 2 .leaf .leaf) (iP2 P13 I_c1a_83 T_c1a) = true := by decide +kernel
theorem w2_c1a_83 : (iP3 P13 I_c1a_83 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_83 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) (.cut 2 .leaf .leaf)) (iP3 P13 I_c1a_83 T_c1a) = true := by decide +kernel
theorem w3_c1a_83 : (iP4 P13 I_c1a_83 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_83 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf .leaf)) (iP4 P13 I_c1a_83 T_c1a) = true := by decide +kernel
theorem bx_c1a_83 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P13.lo:ℝ) ≤ l) (hi : l ≤ (P13.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_83.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_83.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_83 w0_c1a_83 w1_c1a_83 w2_c1a_83 w3_c1a_83 k0_c1a_83 k1_c1a_83 k2_c1a_83 k3_c1a_83 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_84 : Iv := ⟨(19/64), (39/128), (53751/100000), (56801/100000), (55289/100000), (24289/20000), (3714/3125), (120137/100000), (77/256)⟩
theorem ok_c1a_84 : okI P14 I_c1a_84 = true := by decide +kernel
theorem w0_c1a_84 : (iP1 P14 I_c1a_84 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_84 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P14 I_c1a_84 T_c1a) = true := by decide +kernel
theorem w1_c1a_84 : (iP2 P14 I_c1a_84 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_84 : check (.cut 2 .leaf .leaf) (iP2 P14 I_c1a_84 T_c1a) = true := by decide +kernel
theorem w2_c1a_84 : (iP3 P14 I_c1a_84 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_84 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P14 I_c1a_84 T_c1a) = true := by decide +kernel
theorem w3_c1a_84 : (iP4 P14 I_c1a_84 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_84 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P14 I_c1a_84 T_c1a) = true := by decide +kernel
theorem bx_c1a_84 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P14.lo:ℝ) ≤ l) (hi : l ≤ (P14.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_84.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_84.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_84 w0_c1a_84 w1_c1a_84 w2_c1a_84 w3_c1a_84 k0_c1a_84 k1_c1a_84 k2_c1a_84 k3_c1a_84 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_85 : Iv := ⟨(39/128), (5/16), (1371/2500), (28953/50000), (28193/50000), (3714/3125), (29079/25000), (29393/25000), (79/256)⟩
theorem ok_c1a_85 : okI P14 I_c1a_85 = true := by decide +kernel
theorem w0_c1a_85 : (iP1 P14 I_c1a_85 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_85 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P14 I_c1a_85 T_c1a) = true := by decide +kernel
theorem w1_c1a_85 : (iP2 P14 I_c1a_85 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_85 : check (.cut 2 .leaf .leaf) (iP2 P14 I_c1a_85 T_c1a) = true := by decide +kernel
theorem w2_c1a_85 : (iP3 P14 I_c1a_85 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_85 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P14 I_c1a_85 T_c1a) = true := by decide +kernel
theorem w3_c1a_85 : (iP4 P14 I_c1a_85 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_85 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P14 I_c1a_85 T_c1a) = true := by decide +kernel
theorem bx_c1a_85 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P14.lo:ℝ) ≤ l) (hi : l ≤ (P14.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_85.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_85.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_85 w0_c1a_85 w1_c1a_85 w2_c1a_85 w3_c1a_85 k0_c1a_85 k1_c1a_85 k2_c1a_85 k3_c1a_85 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_86 : Iv := ⟨(5/16), (21/64), (49697/100000), (10763/20000), (51779/100000), (29079/25000), (111437/100000), (22769/20000), (41/128)⟩
theorem ok_c1a_86 : okI P11 I_c1a_86 = true := by decide +kernel
theorem w0_c1a_86 : (iP1 P11 I_c1a_86 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_86 : check (.cut 2 .leaf .leaf) (iP1 P11 I_c1a_86 T_c1a) = true := by decide +kernel
theorem w1_c1a_86 : (iP2 P11 I_c1a_86 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_86 : check (.cut 2 .leaf .leaf) (iP2 P11 I_c1a_86 T_c1a) = true := by decide +kernel
theorem w2_c1a_86 : (iP3 P11 I_c1a_86 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_86 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP3 P11 I_c1a_86 T_c1a) = true := by decide +kernel
theorem w3_c1a_86 : (iP4 P11 I_c1a_86 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_86 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP4 P11 I_c1a_86 T_c1a) = true := by decide +kernel
theorem bx_c1a_86 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_86.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_86.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_86 w0_c1a_86 w1_c1a_86 w2_c1a_86 w3_c1a_86 k0_c1a_86 k1_c1a_86 k2_c1a_86 k3_c1a_86 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_87 : Iv := ⟨(5/16), (21/64), (25907/50000), (55947/100000), (53903/100000), (29079/25000), (111437/100000), (22769/20000), (41/128)⟩
theorem ok_c1a_87 : okI P12 I_c1a_87 = true := by decide +kernel
theorem w0_c1a_87 : (iP1 P12 I_c1a_87 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_87 : check (.cut 2 .leaf .leaf) (iP1 P12 I_c1a_87 T_c1a) = true := by decide +kernel
theorem w1_c1a_87 : (iP2 P12 I_c1a_87 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_87 : check (.cut 2 .leaf .leaf) (iP2 P12 I_c1a_87 T_c1a) = true := by decide +kernel
theorem w2_c1a_87 : (iP3 P12 I_c1a_87 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_87 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP3 P12 I_c1a_87 T_c1a) = true := by decide +kernel
theorem w3_c1a_87 : (iP4 P12 I_c1a_87 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_87 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP4 P12 I_c1a_87 T_c1a) = true := by decide +kernel
theorem bx_c1a_87 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P12.lo:ℝ) ≤ l) (hi : l ≤ (P12.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_87.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_87.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_87 w0_c1a_87 w1_c1a_87 w2_c1a_87 w3_c1a_87 k0_c1a_87 k1_c1a_87 k2_c1a_87 k3_c1a_87 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_88 : Iv := ⟨(21/64), (11/32), (51637/100000), (27889/50000), (5373/10000), (111437/100000), (21357/20000), (54541/50000), (43/128)⟩
theorem ok_c1a_88 : okI P11 I_c1a_88 = true := by decide +kernel
theorem w0_c1a_88 : (iP1 P11 I_c1a_88 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_88 : check (.cut 2 .leaf .leaf) (iP1 P11 I_c1a_88 T_c1a) = true := by decide +kernel
theorem w1_c1a_88 : (iP2 P11 I_c1a_88 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_88 : check (.cut 2 .leaf .leaf) (iP2 P11 I_c1a_88 T_c1a) = true := by decide +kernel
theorem w2_c1a_88 : (iP3 P11 I_c1a_88 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_88 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP3 P11 I_c1a_88 T_c1a) = true := by decide +kernel
theorem w3_c1a_88 : (iP4 P11 I_c1a_88 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_88 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP4 P11 I_c1a_88 T_c1a) = true := by decide +kernel
theorem bx_c1a_88 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_88.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_88.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_88 w0_c1a_88 w1_c1a_88 w2_c1a_88 w3_c1a_88 k0_c1a_88 k1_c1a_88 k2_c1a_88 k3_c1a_88 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_89 : Iv := ⟨(21/64), (11/32), (10763/20000), (57967/100000), (27957/50000), (111437/100000), (21357/20000), (54541/50000), (43/128)⟩
theorem ok_c1a_89 : okI P12 I_c1a_89 = true := by decide +kernel
theorem w0_c1a_89 : (iP1 P12 I_c1a_89 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_89 : check (.cut 2 .leaf .leaf) (iP1 P12 I_c1a_89 T_c1a) = true := by decide +kernel
theorem w1_c1a_89 : (iP2 P12 I_c1a_89 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_89 : check (.cut 2 .leaf .leaf) (iP2 P12 I_c1a_89 T_c1a) = true := by decide +kernel
theorem w2_c1a_89 : (iP3 P12 I_c1a_89 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_89 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP3 P12 I_c1a_89 T_c1a) = true := by decide +kernel
theorem w3_c1a_89 : (iP4 P12 I_c1a_89 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_89 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P12 I_c1a_89 T_c1a) = true := by decide +kernel
theorem bx_c1a_89 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P12.lo:ℝ) ≤ l) (hi : l ≤ (P12.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_89.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_89.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_89 w0_c1a_89 w1_c1a_89 w2_c1a_89 w3_c1a_89 k0_c1a_89 k1_c1a_89 k2_c1a_89 k3_c1a_89 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_90 : Iv := ⟨(11/32), (23/64), (53539/100000), (28851/50000), (13911/25000), (21357/20000), (5117/5000), (13067/12500), (45/128)⟩
theorem ok_c1a_90 : okI P11 I_c1a_90 = true := by decide +kernel
theorem w0_c1a_90 : (iP1 P11 I_c1a_90 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_90 : check (.cut 2 .leaf .leaf) (iP1 P11 I_c1a_90 T_c1a) = true := by decide +kernel
theorem w1_c1a_90 : (iP2 P11 I_c1a_90 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_90 : check .leaf (iP2 P11 I_c1a_90 T_c1a) = true := by decide +kernel
theorem w2_c1a_90 : (iP3 P11 I_c1a_90 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_90 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP3 P11 I_c1a_90 T_c1a) = true := by decide +kernel
theorem w3_c1a_90 : (iP4 P11 I_c1a_90 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_90 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P11 I_c1a_90 T_c1a) = true := by decide +kernel
theorem bx_c1a_90 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_90.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_90.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_90 w0_c1a_90 w1_c1a_90 w2_c1a_90 w3_c1a_90 k0_c1a_90 k1_c1a_90 k2_c1a_90 k3_c1a_90 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_91 : Iv := ⟨(23/64), (3/8), (27703/50000), (59591/100000), (57521/100000), (5117/5000), (24521/25000), (25047/25000), (47/128)⟩
theorem ok_c1a_91 : okI P11 I_c1a_91 = true := by decide +kernel
theorem w0_c1a_91 : (iP1 P11 I_c1a_91 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_91 : check (.cut 2 .leaf .leaf) (iP1 P11 I_c1a_91 T_c1a) = true := by decide +kernel
theorem w1_c1a_91 : (iP2 P11 I_c1a_91 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_91 : check .leaf (iP2 P11 I_c1a_91 T_c1a) = true := by decide +kernel
theorem w2_c1a_91 : (iP3 P11 I_c1a_91 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_91 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P11 I_c1a_91 T_c1a) = true := by decide +kernel
theorem w3_c1a_91 : (iP4 P11 I_c1a_91 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_91 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P11 I_c1a_91 T_c1a) = true := by decide +kernel
theorem bx_c1a_91 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_91.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_91.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_91 w0_c1a_91 w1_c1a_91 w2_c1a_91 w3_c1a_91 k0_c1a_91 k1_c1a_91 k2_c1a_91 k3_c1a_91 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_92 : Iv := ⟨(11/32), (23/64), (27889/50000), (59947/100000), (28943/50000), (21357/20000), (5117/5000), (13067/12500), (45/128)⟩
theorem ok_c1a_92 : okI P12 I_c1a_92 = true := by decide +kernel
theorem w0_c1a_92 : (iP1 P12 I_c1a_92 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_92 : check (.cut 2 .leaf .leaf) (iP1 P12 I_c1a_92 T_c1a) = true := by decide +kernel
theorem w1_c1a_92 : (iP2 P12 I_c1a_92 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_92 : check (.cut 2 .leaf .leaf) (iP2 P12 I_c1a_92 T_c1a) = true := by decide +kernel
theorem w2_c1a_92 : (iP3 P12 I_c1a_92 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_92 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P12 I_c1a_92 T_c1a) = true := by decide +kernel
theorem w3_c1a_92 : (iP4 P12 I_c1a_92 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_92 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P12 I_c1a_92 T_c1a) = true := by decide +kernel
theorem bx_c1a_92 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P12.lo:ℝ) ≤ l) (hi : l ≤ (P12.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_92.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_92.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_92 w0_c1a_92 w1_c1a_92 w2_c1a_92 w3_c1a_92 k0_c1a_92 k1_c1a_92 k2_c1a_92 k3_c1a_92 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_93 : Iv := ⟨(23/64), (3/8), (28851/50000), (61889/100000), (59819/100000), (5117/5000), (24521/25000), (25047/25000), (47/128)⟩
theorem ok_c1a_93 : okI P12 I_c1a_93 = true := by decide +kernel
theorem w0_c1a_93 : (iP1 P12 I_c1a_93 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_93 : check (.cut 2 .leaf .leaf) (iP1 P12 I_c1a_93 T_c1a) = true := by decide +kernel
theorem w1_c1a_93 : (iP2 P12 I_c1a_93 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_93 : check (.cut 2 .leaf .leaf) (iP2 P12 I_c1a_93 T_c1a) = true := by decide +kernel
theorem w2_c1a_93 : (iP3 P12 I_c1a_93 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_93 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P12 I_c1a_93 T_c1a) = true := by decide +kernel
theorem w3_c1a_93 : (iP4 P12 I_c1a_93 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_93 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P12 I_c1a_93 T_c1a) = true := by decide +kernel
theorem bx_c1a_93 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P12.lo:ℝ) ≤ l) (hi : l ≤ (P12.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_93.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_93.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_93 w0_c1a_93 w1_c1a_93 w2_c1a_93 w3_c1a_93 k0_c1a_93 k1_c1a_93 k2_c1a_93 k3_c1a_93 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_94 : Iv := ⟨(5/16), (21/64), (26943/50000), (11607/20000), (55983/100000), (29079/25000), (111437/100000), (22769/20000), (41/128)⟩
theorem ok_c1a_94 : okI P13 I_c1a_94 = true := by decide +kernel
theorem w0_c1a_94 : (iP1 P13 I_c1a_94 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_94 : check (.cut 2 .leaf .leaf) (iP1 P13 I_c1a_94 T_c1a) = true := by decide +kernel
theorem w1_c1a_94 : (iP2 P13 I_c1a_94 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_94 : check (.cut 2 .leaf .leaf) (iP2 P13 I_c1a_94 T_c1a) = true := by decide +kernel
theorem w2_c1a_94 : (iP3 P13 I_c1a_94 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_94 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP3 P13 I_c1a_94 T_c1a) = true := by decide +kernel
theorem w3_c1a_94 : (iP4 P13 I_c1a_94 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_94 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P13 I_c1a_94 T_c1a) = true := by decide +kernel
theorem bx_c1a_94 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P13.lo:ℝ) ≤ l) (hi : l ≤ (P13.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_94.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_94.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_94 w0_c1a_94 w1_c1a_94 w2_c1a_94 w3_c1a_94 k0_c1a_94 k1_c1a_94 k2_c1a_94 k3_c1a_94 M lo hi Y0 he0 he1 x0 x1 hr hw
end FPL.Disp.Mixed.Window
