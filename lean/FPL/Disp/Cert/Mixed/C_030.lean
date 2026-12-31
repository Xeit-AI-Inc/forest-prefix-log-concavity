import FPL.Disp.Mixed.Data

/-!
# 5.6(b) (computation) on [1.61, 2.51], part 030

Kernel checks of cells of the certificate of `FPL/Disp/Mixed/Window.lean`: on each cell four polynomials are positive.

S is claimed, not established.
-/

namespace FPL.Disp.Mixed.Window
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
def I_c24_26 : Iv := ⟨(3/16), (13/64), (1319/5000), (6991/20000), (30761/100000), (83699/50000), (79697/50000), (32663/20000), (25/128)⟩
theorem ok_c24_26 : okI P1 I_c24_26 = true := by decide +kernel
theorem w0_c24_26 : (iP1 P1 I_c24_26 T_c24).wf = true := by decide +kernel
theorem k0_c24_26 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P1 I_c24_26 T_c24) = true := by decide +kernel
theorem w1_c24_26 : (iP2 P1 I_c24_26 T_c24).wf = true := by decide +kernel
theorem k1_c24_26 : check (.cut 2 .leaf .leaf) (iP2 P1 I_c24_26 T_c24) = true := by decide +kernel
theorem w2_c24_26 : (iP3 P1 I_c24_26 T_c24).wf = true := by decide +kernel
theorem k2_c24_26 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP3 P1 I_c24_26 T_c24) = true := by decide +kernel
theorem w3_c24_26 : (iP4 P1 I_c24_26 T_c24).wf = true := by decide +kernel
theorem k3_c24_26 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P1 I_c24_26 T_c24) = true := by decide +kernel
theorem bx_c24_26 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_26.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_26.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_26 w0_c24_26 w1_c24_26 w2_c24_26 w3_c24_26 k0_c24_26 k1_c24_26 k2_c24_26 k3_c24_26 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_27 : Iv := ⟨(13/64), (7/32), (14147/50000), (37199/100000), (32847/100000), (79697/50000), (151983/100000), (155619/100000), (27/128)⟩
theorem ok_c24_27 : okI P1 I_c24_27 = true := by decide +kernel
theorem w0_c24_27 : (iP1 P1 I_c24_27 T_c24).wf = true := by decide +kernel
theorem k0_c24_27 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P1 I_c24_27 T_c24) = true := by decide +kernel
theorem w1_c24_27 : (iP2 P1 I_c24_27 T_c24).wf = true := by decide +kernel
theorem k1_c24_27 : check (.cut 2 .leaf .leaf) (iP2 P1 I_c24_27 T_c24) = true := by decide +kernel
theorem w2_c24_27 : (iP3 P1 I_c24_27 T_c24).wf = true := by decide +kernel
theorem k2_c24_27 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP3 P1 I_c24_27 T_c24) = true := by decide +kernel
theorem w3_c24_27 : (iP4 P1 I_c24_27 T_c24).wf = true := by decide +kernel
theorem k3_c24_27 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P1 I_c24_27 T_c24) = true := by decide +kernel
theorem bx_c24_27 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_27.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_27.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_27 w0_c24_27 w1_c24_27 w2_c24_27 w3_c24_27 k0_c24_27 k1_c24_27 k2_c24_27 k3_c24_27 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_28 : Iv := ⟨(7/32), (1/4), (7543/25000), (37757/100000), (17019/50000), (151983/100000), (13863/10000), (145083/100000), (15/64)⟩
theorem ok_c24_28 : okI P5 I_c24_28 = true := by decide +kernel
theorem w0_c24_28 : (iP1 P5 I_c24_28 T_c24).wf = true := by decide +kernel
theorem k0_c24_28 : check (.cut 2 .leaf .leaf) (iP1 P5 I_c24_28 T_c24) = true := by decide +kernel
theorem w1_c24_28 : (iP2 P5 I_c24_28 T_c24).wf = true := by decide +kernel
theorem k1_c24_28 : check (.cut 2 .leaf .leaf) (iP2 P5 I_c24_28 T_c24) = true := by decide +kernel
theorem w2_c24_28 : (iP3 P5 I_c24_28 T_c24).wf = true := by decide +kernel
theorem k2_c24_28 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP3 P5 I_c24_28 T_c24) = true := by decide +kernel
theorem w3_c24_28 : (iP4 P5 I_c24_28 T_c24).wf = true := by decide +kernel
theorem k3_c24_28 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P5 I_c24_28 T_c24) = true := by decide +kernel
theorem bx_c24_28 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_28.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_28.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_28 w0_c24_28 w1_c24_28 w2_c24_28 w3_c24_28 k0_c24_28 k1_c24_28 k2_c24_28 k3_c24_28 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_29 : Iv := ⟨(7/32), (1/4), (33747/100000), (41541/100000), (37721/100000), (151983/100000), (13863/10000), (145083/100000), (15/64)⟩
theorem ok_c24_29 : okI P6 I_c24_29 = true := by decide +kernel
theorem w0_c24_29 : (iP1 P6 I_c24_29 T_c24).wf = true := by decide +kernel
theorem k0_c24_29 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P6 I_c24_29 T_c24) = true := by decide +kernel
theorem w1_c24_29 : (iP2 P6 I_c24_29 T_c24).wf = true := by decide +kernel
theorem k1_c24_29 : check (.cut 2 .leaf .leaf) (iP2 P6 I_c24_29 T_c24) = true := by decide +kernel
theorem w2_c24_29 : (iP3 P6 I_c24_29 T_c24).wf = true := by decide +kernel
theorem k2_c24_29 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P6 I_c24_29 T_c24) = true := by decide +kernel
theorem w3_c24_29 : (iP4 P6 I_c24_29 T_c24).wf = true := by decide +kernel
theorem k3_c24_29 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P6 I_c24_29 T_c24) = true := by decide +kernel
theorem bx_c24_29 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_29.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_29.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_29 w0_c24_29 w1_c24_29 w2_c24_29 w3_c24_29 k0_c24_29 k1_c24_29 k2_c24_29 k3_c24_29 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_30 : Iv := ⟨(3/16), (13/64), (1633/5000), (103/250), (18511/50000), (83699/50000), (79697/50000), (32663/20000), (25/128)⟩
theorem ok_c24_30 : okI P2 I_c24_30 = true := by decide +kernel
theorem w0_c24_30 : (iP1 P2 I_c24_30 T_c24).wf = true := by decide +kernel
theorem k0_c24_30 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_c24_30 T_c24) = true := by decide +kernel
theorem w1_c24_30 : (iP2 P2 I_c24_30 T_c24).wf = true := by decide +kernel
theorem k1_c24_30 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_c24_30 T_c24) = true := by decide +kernel
theorem w2_c24_30 : (iP3 P2 I_c24_30 T_c24).wf = true := by decide +kernel
theorem k2_c24_30 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP3 P2 I_c24_30 T_c24) = true := by decide +kernel
theorem w3_c24_30 : (iP4 P2 I_c24_30 T_c24).wf = true := by decide +kernel
theorem k3_c24_30 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP4 P2 I_c24_30 T_c24) = true := by decide +kernel
theorem bx_c24_30 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_30.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_30.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_30 w0_c24_30 w1_c24_30 w2_c24_30 w3_c24_30 k0_c24_30 k1_c24_30 k2_c24_30 k3_c24_30 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_31 : Iv := ⟨(13/64), (7/32), (6991/20000), (10941/25000), (19729/50000), (79697/50000), (151983/100000), (155619/100000), (27/128)⟩
theorem ok_c24_31 : okI P2 I_c24_31 = true := by decide +kernel
theorem w0_c24_31 : (iP1 P2 I_c24_31 T_c24).wf = true := by decide +kernel
theorem k0_c24_31 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_c24_31 T_c24) = true := by decide +kernel
theorem w1_c24_31 : (iP2 P2 I_c24_31 T_c24).wf = true := by decide +kernel
theorem k1_c24_31 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_c24_31 T_c24) = true := by decide +kernel
theorem w2_c24_31 : (iP3 P2 I_c24_31 T_c24).wf = true := by decide +kernel
theorem k2_c24_31 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP3 P2 I_c24_31 T_c24) = true := by decide +kernel
theorem w3_c24_31 : (iP4 P2 I_c24_31 T_c24).wf = true := by decide +kernel
theorem k3_c24_31 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP4 P2 I_c24_31 T_c24) = true := by decide +kernel
theorem bx_c24_31 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_31.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_31.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_31 w0_c24_31 w1_c24_31 w2_c24_31 w3_c24_31 k0_c24_31 k1_c24_31 k2_c24_31 k3_c24_31 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_32 : Iv := ⟨(7/32), (1/4), (37199/100000), (1522/3125), (21559/50000), (151983/100000), (13863/10000), (145083/100000), (15/64)⟩
theorem ok_c24_32 : okI P2 I_c24_32 = true := by decide +kernel
theorem w0_c24_32 : (iP1 P2 I_c24_32 T_c24).wf = true := by decide +kernel
theorem k0_c24_32 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_c24_32 T_c24) = true := by decide +kernel
theorem w1_c24_32 : (iP2 P2 I_c24_32 T_c24).wf = true := by decide +kernel
theorem k1_c24_32 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_c24_32 T_c24) = true := by decide +kernel
theorem w2_c24_32 : (iP3 P2 I_c24_32 T_c24).wf = true := by decide +kernel
theorem k2_c24_32 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf .leaf)) (iP3 P2 I_c24_32 T_c24) = true := by decide +kernel
theorem w3_c24_32 : (iP4 P2 I_c24_32 T_c24).wf = true := by decide +kernel
theorem k3_c24_32 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP4 P2 I_c24_32 T_c24) = true := by decide +kernel
theorem bx_c24_32 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_32.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_32.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_32 w0_c24_32 w1_c24_32 w2_c24_32 w3_c24_32 k0_c24_32 k1_c24_32 k2_c24_32 k3_c24_32 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_33 : Iv := ⟨(1/4), (9/32), (1353/4000), (41613/100000), (9449/25000), (13863/10000), (31713/25000), (66283/50000), (17/64)⟩
theorem ok_c24_33 : okI P5 I_c24_33 = true := by decide +kernel
theorem w0_c24_33 : (iP1 P5 I_c24_33 T_c24).wf = true := by decide +kernel
theorem k0_c24_33 : check (.cut 2 .leaf .leaf) (iP1 P5 I_c24_33 T_c24) = true := by decide +kernel
theorem w1_c24_33 : (iP2 P5 I_c24_33 T_c24).wf = true := by decide +kernel
theorem k1_c24_33 : check (.cut 2 .leaf .leaf) (iP2 P5 I_c24_33 T_c24) = true := by decide +kernel
theorem w2_c24_33 : (iP3 P5 I_c24_33 T_c24).wf = true := by decide +kernel
theorem k2_c24_33 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP3 P5 I_c24_33 T_c24) = true := by decide +kernel
theorem w3_c24_33 : (iP4 P5 I_c24_33 T_c24).wf = true := by decide +kernel
theorem k3_c24_33 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 1 .leaf .leaf)) .leaf) .leaf))) (iP4 P5 I_c24_33 T_c24) = true := by decide +kernel
theorem bx_c24_33 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_33.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_33.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_33 w0_c24_33 w1_c24_33 w2_c24_33 w3_c24_33 k0_c24_33 k1_c24_33 k2_c24_33 k3_c24_33 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_34 : Iv := ⟨(1/4), (9/32), (37757/100000), (22851/50000), (4181/10000), (13863/10000), (31713/25000), (66283/50000), (17/64)⟩
theorem ok_c24_34 : okI P6 I_c24_34 = true := by decide +kernel
theorem w0_c24_34 : (iP1 P6 I_c24_34 T_c24).wf = true := by decide +kernel
theorem k0_c24_34 : check (.cut 2 .leaf .leaf) (iP1 P6 I_c24_34 T_c24) = true := by decide +kernel
theorem w1_c24_34 : (iP2 P6 I_c24_34 T_c24).wf = true := by decide +kernel
theorem k1_c24_34 : check (.cut 2 .leaf .leaf) (iP2 P6 I_c24_34 T_c24) = true := by decide +kernel
theorem w2_c24_34 : (iP3 P6 I_c24_34 T_c24).wf = true := by decide +kernel
theorem k2_c24_34 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P6 I_c24_34 T_c24) = true := by decide +kernel
theorem w3_c24_34 : (iP4 P6 I_c24_34 T_c24).wf = true := by decide +kernel
theorem k3_c24_34 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P6 I_c24_34 T_c24) = true := by decide +kernel
theorem bx_c24_34 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_34.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_34.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_34 w0_c24_34 w1_c24_34 w2_c24_34 w3_c24_34 k0_c24_34 k1_c24_34 k2_c24_34 k3_c24_34 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_35 : Iv := ⟨(9/32), (19/64), (37349/100000), (43487/100000), (20233/50000), (31713/25000), (24289/20000), (124111/100000), (37/128)⟩
theorem ok_c24_35 : okI P5 I_c24_35 = true := by decide +kernel
theorem w0_c24_35 : (iP1 P5 I_c24_35 T_c24).wf = true := by decide +kernel
theorem k0_c24_35 : check (.cut 2 .leaf .leaf) (iP1 P5 I_c24_35 T_c24) = true := by decide +kernel
theorem w1_c24_35 : (iP2 P5 I_c24_35 T_c24).wf = true := by decide +kernel
theorem k1_c24_35 : check .leaf (iP2 P5 I_c24_35 T_c24) = true := by decide +kernel
theorem w2_c24_35 : (iP3 P5 I_c24_35 T_c24).wf = true := by decide +kernel
theorem k2_c24_35 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P5 I_c24_35 T_c24) = true := by decide +kernel
theorem w3_c24_35 : (iP4 P5 I_c24_35 T_c24).wf = true := by decide +kernel
theorem k3_c24_35 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P5 I_c24_35 T_c24) = true := by decide +kernel
theorem bx_c24_35 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_35.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_35.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_35 w0_c24_35 w1_c24_35 w2_c24_35 w3_c24_35 k0_c24_35 k1_c24_35 k2_c24_35 k3_c24_35 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_36 : Iv := ⟨(19/64), (5/16), (19533/50000), (22663/50000), (21123/50000), (24289/20000), (29079/25000), (59423/50000), (39/128)⟩
theorem ok_c24_36 : okI P5 I_c24_36 = true := by decide +kernel
theorem w0_c24_36 : (iP1 P5 I_c24_36 T_c24).wf = true := by decide +kernel
theorem k0_c24_36 : check (.cut 2 .leaf .leaf) (iP1 P5 I_c24_36 T_c24) = true := by decide +kernel
theorem w1_c24_36 : (iP2 P5 I_c24_36 T_c24).wf = true := by decide +kernel
theorem k1_c24_36 : check .leaf (iP2 P5 I_c24_36 T_c24) = true := by decide +kernel
theorem w2_c24_36 : (iP3 P5 I_c24_36 T_c24).wf = true := by decide +kernel
theorem k2_c24_36 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P5 I_c24_36 T_c24) = true := by decide +kernel
theorem w3_c24_36 : (iP4 P5 I_c24_36 T_c24).wf = true := by decide +kernel
theorem k3_c24_36 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P5 I_c24_36 T_c24) = true := by decide +kernel
theorem bx_c24_36 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_36.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_36.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_36 w0_c24_36 w1_c24_36 w2_c24_36 w3_c24_36 k0_c24_36 k1_c24_36 k2_c24_36 k3_c24_36 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_37 : Iv := ⟨(9/32), (5/16), (41613/100000), (49697/100000), (22869/50000), (31713/25000), (29079/25000), (30361/25000), (19/64)⟩
theorem ok_c24_37 : okI P6 I_c24_37 = true := by decide +kernel
theorem w0_c24_37 : (iP1 P6 I_c24_37 T_c24).wf = true := by decide +kernel
theorem k0_c24_37 : check (.cut 2 .leaf .leaf) (iP1 P6 I_c24_37 T_c24) = true := by decide +kernel
theorem w1_c24_37 : (iP2 P6 I_c24_37 T_c24).wf = true := by decide +kernel
theorem k1_c24_37 : check (.cut 2 .leaf .leaf) (iP2 P6 I_c24_37 T_c24) = true := by decide +kernel
theorem w2_c24_37 : (iP3 P6 I_c24_37 T_c24).wf = true := by decide +kernel
theorem k2_c24_37 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P6 I_c24_37 T_c24) = true := by decide +kernel
theorem w3_c24_37 : (iP4 P6 I_c24_37 T_c24).wf = true := by decide +kernel
theorem k3_c24_37 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P6 I_c24_37 T_c24) = true := by decide +kernel
theorem bx_c24_37 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_37.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_37.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_37 w0_c24_37 w1_c24_37 w2_c24_37 w3_c24_37 k0_c24_37 k1_c24_37 k2_c24_37 k3_c24_37 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_38 : Iv := ⟨(5/16), (11/32), (20377/50000), (9301/20000), (5459/12500), (29079/25000), (21357/20000), (22287/20000), (21/64)⟩
theorem ok_c24_38 : okI P9 I_c24_38 = true := by decide +kernel
theorem w0_c24_38 : (iP1 P9 I_c24_38 T_c24).wf = true := by decide +kernel
theorem k0_c24_38 : check (.cut 2 .leaf .leaf) (iP1 P9 I_c24_38 T_c24) = true := by decide +kernel
theorem w1_c24_38 : (iP2 P9 I_c24_38 T_c24).wf = true := by decide +kernel
theorem k1_c24_38 : check .leaf (iP2 P9 I_c24_38 T_c24) = true := by decide +kernel
theorem w2_c24_38 : (iP3 P9 I_c24_38 T_c24).wf = true := by decide +kernel
theorem k2_c24_38 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP3 P9 I_c24_38 T_c24) = true := by decide +kernel
theorem w3_c24_38 : (iP4 P9 I_c24_38 T_c24).wf = true := by decide +kernel
theorem k3_c24_38 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P9 I_c24_38 T_c24) = true := by decide +kernel
theorem bx_c24_38 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P9.lo:ℝ) ≤ l) (hi : l ≤ (P9.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_38.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_38.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_38 w0_c24_38 w1_c24_38 w2_c24_38 w3_c24_38 k0_c24_38 k1_c24_38 k2_c24_38 k3_c24_38 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_39 : Iv := ⟨(5/16), (11/32), (21533/50000), (9781/20000), (4603/10000), (29079/25000), (21357/20000), (22287/20000), (21/64)⟩
theorem ok_c24_39 : okI P10 I_c24_39 = true := by decide +kernel
theorem w0_c24_39 : (iP1 P10 I_c24_39 T_c24).wf = true := by decide +kernel
theorem k0_c24_39 : check (.cut 2 .leaf .leaf) (iP1 P10 I_c24_39 T_c24) = true := by decide +kernel
theorem w1_c24_39 : (iP2 P10 I_c24_39 T_c24).wf = true := by decide +kernel
theorem k1_c24_39 : check .leaf (iP2 P10 I_c24_39 T_c24) = true := by decide +kernel
theorem w2_c24_39 : (iP3 P10 I_c24_39 T_c24).wf = true := by decide +kernel
theorem k2_c24_39 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P10 I_c24_39 T_c24) = true := by decide +kernel
theorem w3_c24_39 : (iP4 P10 I_c24_39 T_c24).wf = true := by decide +kernel
theorem k3_c24_39 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P10 I_c24_39 T_c24) = true := by decide +kernel
theorem bx_c24_39 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P10.lo:ℝ) ≤ l) (hi : l ≤ (P10.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_39.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_39.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_39 w0_c24_39 w1_c24_39 w2_c24_39 w3_c24_39 k0_c24_39 k1_c24_39 k2_c24_39 k3_c24_39 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_40 : Iv := ⟨(11/32), (3/8), (22023/50000), (4983/10000), (23491/50000), (21357/20000), (24521/25000), (51169/50000), (23/64)⟩
theorem ok_c24_40 : okI P9 I_c24_40 = true := by decide +kernel
theorem w0_c24_40 : (iP1 P9 I_c24_40 T_c24).wf = true := by decide +kernel
theorem k0_c24_40 : check .leaf (iP1 P9 I_c24_40 T_c24) = true := by decide +kernel
theorem w1_c24_40 : (iP2 P9 I_c24_40 T_c24).wf = true := by decide +kernel
theorem k1_c24_40 : check .leaf (iP2 P9 I_c24_40 T_c24) = true := by decide +kernel
theorem w2_c24_40 : (iP3 P9 I_c24_40 T_c24).wf = true := by decide +kernel
theorem k2_c24_40 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP3 P9 I_c24_40 T_c24) = true := by decide +kernel
theorem w3_c24_40 : (iP4 P9 I_c24_40 T_c24).wf = true := by decide +kernel
theorem k3_c24_40 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP4 P9 I_c24_40 T_c24) = true := by decide +kernel
theorem bx_c24_40 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P9.lo:ℝ) ≤ l) (hi : l ≤ (P9.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_40.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_40.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_40 w0_c24_40 w1_c24_40 w2_c24_40 w3_c24_40 k0_c24_40 k1_c24_40 k2_c24_40 k3_c24_40 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_41 : Iv := ⟨(11/32), (3/8), (9301/20000), (52361/100000), (49477/100000), (21357/20000), (24521/25000), (51169/50000), (23/64)⟩
theorem ok_c24_41 : okI P10 I_c24_41 = true := by decide +kernel
theorem w0_c24_41 : (iP1 P10 I_c24_41 T_c24).wf = true := by decide +kernel
theorem k0_c24_41 : check (.cut 2 .leaf .leaf) (iP1 P10 I_c24_41 T_c24) = true := by decide +kernel
theorem w1_c24_41 : (iP2 P10 I_c24_41 T_c24).wf = true := by decide +kernel
theorem k1_c24_41 : check .leaf (iP2 P10 I_c24_41 T_c24) = true := by decide +kernel
theorem w2_c24_41 : (iP3 P10 I_c24_41 T_c24).wf = true := by decide +kernel
theorem k2_c24_41 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P10 I_c24_41 T_c24) = true := by decide +kernel
theorem w3_c24_41 : (iP4 P10 I_c24_41 T_c24).wf = true := by decide +kernel
theorem k3_c24_41 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P10 I_c24_41 T_c24) = true := by decide +kernel
theorem bx_c24_41 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P10.lo:ℝ) ≤ l) (hi : l ≤ (P10.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_41.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_41.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_41 w0_c24_41 w1_c24_41 w2_c24_41 w3_c24_41 k0_c24_41 k1_c24_41 k2_c24_41 k3_c24_41 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_42 : Iv := ⟨(5/16), (11/32), (22663/50000), (53539/100000), (24759/50000), (29079/25000), (21357/20000), (22287/20000), (21/64)⟩
theorem ok_c24_42 : okI P6 I_c24_42 = true := by decide +kernel
theorem w0_c24_42 : (iP1 P6 I_c24_42 T_c24).wf = true := by decide +kernel
theorem k0_c24_42 : check (.cut 2 .leaf .leaf) (iP1 P6 I_c24_42 T_c24) = true := by decide +kernel
theorem w1_c24_42 : (iP2 P6 I_c24_42 T_c24).wf = true := by decide +kernel
theorem k1_c24_42 : check (.cut 2 .leaf .leaf) (iP2 P6 I_c24_42 T_c24) = true := by decide +kernel
theorem w2_c24_42 : (iP3 P6 I_c24_42 T_c24).wf = true := by decide +kernel
theorem k2_c24_42 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P6 I_c24_42 T_c24) = true := by decide +kernel
theorem w3_c24_42 : (iP4 P6 I_c24_42 T_c24).wf = true := by decide +kernel
theorem k3_c24_42 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P6 I_c24_42 T_c24) = true := by decide +kernel
theorem bx_c24_42 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_42.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_42.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_42 w0_c24_42 w1_c24_42 w2_c24_42 w3_c24_42 k0_c24_42 k1_c24_42 k2_c24_42 k3_c24_42 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_43 : Iv := ⟨(11/32), (3/8), (9781/20000), (28619/50000), (1329/2500), (21357/20000), (24521/25000), (51169/50000), (23/64)⟩
theorem ok_c24_43 : okI P6 I_c24_43 = true := by decide +kernel
theorem w0_c24_43 : (iP1 P6 I_c24_43 T_c24).wf = true := by decide +kernel
theorem k0_c24_43 : check (.cut 2 .leaf .leaf) (iP1 P6 I_c24_43 T_c24) = true := by decide +kernel
theorem w1_c24_43 : (iP2 P6 I_c24_43 T_c24).wf = true := by decide +kernel
theorem k1_c24_43 : check .leaf (iP2 P6 I_c24_43 T_c24) = true := by decide +kernel
theorem w2_c24_43 : (iP3 P6 I_c24_43 T_c24).wf = true := by decide +kernel
theorem k2_c24_43 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P6 I_c24_43 T_c24) = true := by decide +kernel
theorem w3_c24_43 : (iP4 P6 I_c24_43 T_c24).wf = true := by decide +kernel
theorem k3_c24_43 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P6 I_c24_43 T_c24) = true := by decide +kernel
theorem bx_c24_43 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_43.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_43.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_43 w0_c24_43 w1_c24_43 w2_c24_43 w3_c24_43 k0_c24_43 k1_c24_43 k2_c24_43 k3_c24_43 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_44 : Iv := ⟨(1/4), (9/32), (41541/100000), (49631/100000), (45669/100000), (13863/10000), (31713/25000), (66283/50000), (17/64)⟩
theorem ok_c24_44 : okI P3 I_c24_44 = true := by decide +kernel
theorem w0_c24_44 : (iP1 P3 I_c24_44 T_c24).wf = true := by decide +kernel
theorem k0_c24_44 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P3 I_c24_44 T_c24) = true := by decide +kernel
theorem w1_c24_44 : (iP2 P3 I_c24_44 T_c24).wf = true := by decide +kernel
theorem k1_c24_44 : check (.cut 2 .leaf .leaf) (iP2 P3 I_c24_44 T_c24) = true := by decide +kernel
theorem w2_c24_44 : (iP3 P3 I_c24_44 T_c24).wf = true := by decide +kernel
theorem k2_c24_44 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P3 I_c24_44 T_c24) = true := by decide +kernel
theorem w3_c24_44 : (iP4 P3 I_c24_44 T_c24).wf = true := by decide +kernel
theorem k3_c24_44 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P3 I_c24_44 T_c24) = true := by decide +kernel
theorem bx_c24_44 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_44.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_44.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_44 w0_c24_44 w1_c24_44 w2_c24_44 w3_c24_44 k0_c24_44 k1_c24_44 k2_c24_44 k3_c24_44 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_45 : Iv := ⟨(1/4), (9/32), (22593/50000), (53411/100000), (9877/20000), (13863/10000), (31713/25000), (66283/50000), (17/64)⟩
theorem ok_c24_45 : okI P4 I_c24_45 = true := by decide +kernel
theorem w0_c24_45 : (iP1 P4 I_c24_45 T_c24).wf = true := by decide +kernel
theorem k0_c24_45 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_c24_45 T_c24) = true := by decide +kernel
theorem w1_c24_45 : (iP2 P4 I_c24_45 T_c24).wf = true := by decide +kernel
theorem k1_c24_45 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P4 I_c24_45 T_c24) = true := by decide +kernel
theorem w2_c24_45 : (iP3 P4 I_c24_45 T_c24).wf = true := by decide +kernel
theorem k2_c24_45 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P4 I_c24_45 T_c24) = true := by decide +kernel
theorem w3_c24_45 : (iP4 P4 I_c24_45 T_c24).wf = true := by decide +kernel
theorem k3_c24_45 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P4 I_c24_45 T_c24) = true := by decide +kernel
theorem bx_c24_45 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_45.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_45.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_45 w0_c24_45 w1_c24_45 w2_c24_45 w3_c24_45 k0_c24_45 k1_c24_45 k2_c24_45 k3_c24_45 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_46 : Iv := ⟨(9/32), (5/16), (22851/50000), (26943/50000), (49879/100000), (31713/25000), (29079/25000), (30361/25000), (19/64)⟩
theorem ok_c24_46 : okI P3 I_c24_46 = true := by decide +kernel
theorem w0_c24_46 : (iP1 P3 I_c24_46 T_c24).wf = true := by decide +kernel
theorem k0_c24_46 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P3 I_c24_46 T_c24) = true := by decide +kernel
theorem w1_c24_46 : (iP2 P3 I_c24_46 T_c24).wf = true := by decide +kernel
theorem k1_c24_46 : check (.cut 2 .leaf .leaf) (iP2 P3 I_c24_46 T_c24) = true := by decide +kernel
theorem w2_c24_46 : (iP3 P3 I_c24_46 T_c24).wf = true := by decide +kernel
theorem k2_c24_46 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P3 I_c24_46 T_c24) = true := by decide +kernel
theorem w3_c24_46 : (iP4 P3 I_c24_46 T_c24).wf = true := by decide +kernel
theorem k3_c24_46 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P3 I_c24_46 T_c24) = true := by decide +kernel
theorem bx_c24_46 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_46.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_46.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_46 w0_c24_46 w1_c24_46 w2_c24_46 w3_c24_46 k0_c24_46 k1_c24_46 k2_c24_46 k3_c24_46 M lo hi Y0 he0 he1 x0 x1 hr hw
end FPL.Disp.Mixed.Window
