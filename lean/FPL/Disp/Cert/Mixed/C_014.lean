import FPL.Disp.Mixed.Data

/-!
# 5.6(b) (computation) on [1.61, 2.51], part 014

Kernel checks of cells of the certificate of `FPL/Disp/Mixed/Window.lean`: on each cell four polynomials are positive.

S is claimed, not established.
-/

namespace FPL.Disp.Mixed.Window
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
def I_c20_6 : Iv := ⟨(1/32), (1/16), (1227/25000), (3643/25000), (4929/50000), (173287/50000), (13863/5000), (153013/50000), (3/64)⟩
theorem ok_c20_6 : okI P0 I_c20_6 = true := by decide +kernel
theorem w0_c20_6 : (iP1 P0 I_c20_6 T_c20).wf = true := by decide +kernel
theorem k0_c20_6 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_c20_6 T_c20) = true := by decide +kernel
theorem w1_c20_6 : (iP2 P0 I_c20_6 T_c20).wf = true := by decide +kernel
theorem k1_c20_6 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P0 I_c20_6 T_c20) = true := by decide +kernel
theorem w2_c20_6 : (iP3 P0 I_c20_6 T_c20).wf = true := by decide +kernel
theorem k2_c20_6 : check (.cut 2 .leaf .leaf) (iP3 P0 I_c20_6 T_c20) = true := by decide +kernel
theorem w3_c20_6 : (iP4 P0 I_c20_6 T_c20).wf = true := by decide +kernel
theorem k3_c20_6 : check (.cut 2 (.cut 1 .leaf .leaf) (.cut 2 .leaf (.cut 1 .leaf .leaf))) (iP4 P0 I_c20_6 T_c20) = true := by decide +kernel
theorem bx_c20_6 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_6.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_6.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_6 w0_c20_6 w1_c20_6 w2_c20_6 w3_c20_6 k0_c20_6 k1_c20_6 k2_c20_6 k3_c20_6 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_7 : Iv := ⟨(1/16), (3/32), (9587/100000), (5283/25000), (15527/100000), (13863/5000), (236713/100000), (7967/3125), (5/64)⟩
theorem ok_c20_7 : okI P0 I_c20_7 = true := by decide +kernel
theorem w0_c20_7 : (iP1 P0 I_c20_7 T_c20).wf = true := by decide +kernel
theorem k0_c20_7 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_c20_7 T_c20) = true := by decide +kernel
theorem w1_c20_7 : (iP2 P0 I_c20_7 T_c20).wf = true := by decide +kernel
theorem k1_c20_7 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 (.cut 1 .leaf .leaf) .leaf) .leaf)) .leaf) (iP2 P0 I_c20_7 T_c20) = true := by decide +kernel
theorem w2_c20_7 : (iP3 P0 I_c20_7 T_c20).wf = true := by decide +kernel
theorem k2_c20_7 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P0 I_c20_7 T_c20) = true := by decide +kernel
theorem w3_c20_7 : (iP4 P0 I_c20_7 T_c20).wf = true := by decide +kernel
theorem k3_c20_7 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 (.cut 1 (.cut 2 .leaf .leaf) (.cut 2 .leaf .leaf)) (.cut 1 .leaf .leaf)) .leaf)) (.cut 1 .leaf .leaf)) (iP4 P0 I_c20_7 T_c20) = true := by decide +kernel
theorem bx_c20_7 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_7.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_7.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_7 w0_c20_7 w1_c20_7 w2_c20_7 w3_c20_7 k0_c20_7 k1_c20_7 k2_c20_7 k3_c20_7 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_8 : Iv := ⟨(3/32), (1/8), (14057/100000), (3411/12500), (5223/25000), (236713/100000), (41589/20000), (221297/100000), (7/64)⟩
theorem ok_c20_8 : okI P0 I_c20_8 = true := by decide +kernel
theorem w0_c20_8 : (iP1 P0 I_c20_8 T_c20).wf = true := by decide +kernel
theorem k0_c20_8 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_c20_8 T_c20) = true := by decide +kernel
theorem w1_c20_8 : (iP2 P0 I_c20_8 T_c20).wf = true := by decide +kernel
theorem k1_c20_8 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP2 P0 I_c20_8 T_c20) = true := by decide +kernel
theorem w2_c20_8 : (iP3 P0 I_c20_8 T_c20).wf = true := by decide +kernel
theorem k2_c20_8 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P0 I_c20_8 T_c20) = true := by decide +kernel
theorem w3_c20_8 : (iP4 P0 I_c20_8 T_c20).wf = true := by decide +kernel
theorem k3_c20_8 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 (.cut 1 .leaf .leaf) .leaf) .leaf)) .leaf) (iP4 P0 I_c20_8 T_c20) = true := by decide +kernel
theorem bx_c20_8 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_8.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_8.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_8 w0_c20_8 w1_c20_8 w2_c20_8 w3_c20_8 k0_c20_8 k1_c20_8 k2_c20_8 k3_c20_8 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_9 : Iv := ⟨(1/8), (5/32), (573/3125), (872/3125), (5809/25000), (41589/20000), (18563/10000), (39233/20000), (9/64)⟩
theorem ok_c20_9 : okI P1 I_c20_9 = true := by decide +kernel
theorem w0_c20_9 : (iP1 P1 I_c20_9 T_c20).wf = true := by decide +kernel
theorem k0_c20_9 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P1 I_c20_9 T_c20) = true := by decide +kernel
theorem w1_c20_9 : (iP2 P1 I_c20_9 T_c20).wf = true := by decide +kernel
theorem k1_c20_9 : check (.cut 2 .leaf .leaf) (iP2 P1 I_c20_9 T_c20) = true := by decide +kernel
theorem w2_c20_9 : (iP3 P1 I_c20_9 T_c20).wf = true := by decide +kernel
theorem k2_c20_9 : check (.cut 2 .leaf .leaf) (iP3 P1 I_c20_9 T_c20) = true := by decide +kernel
theorem w3_c20_9 : (iP4 P1 I_c20_9 T_c20).wf = true := by decide +kernel
theorem k3_c20_9 : check (.cut 2 .leaf .leaf) (iP4 P1 I_c20_9 T_c20) = true := by decide +kernel
theorem bx_c20_9 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_9.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_9.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_9 w0_c20_9 w1_c20_9 w2_c20_9 w3_c20_9 k0_c20_9 k1_c20_9 k2_c20_9 k3_c20_9 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_10 : Iv := ⟨(1/8), (5/32), (716/3125), (33087/100000), (2813/10000), (41589/20000), (18563/10000), (39233/20000), (9/64)⟩
theorem ok_c20_10 : okI P2 I_c20_10 = true := by decide +kernel
theorem w0_c20_10 : (iP1 P2 I_c20_10 T_c20).wf = true := by decide +kernel
theorem k0_c20_10 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_c20_10 T_c20) = true := by decide +kernel
theorem w1_c20_10 : (iP2 P2 I_c20_10 T_c20).wf = true := by decide +kernel
theorem k1_c20_10 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_c20_10 T_c20) = true := by decide +kernel
theorem w2_c20_10 : (iP3 P2 I_c20_10 T_c20).wf = true := by decide +kernel
theorem k2_c20_10 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P2 I_c20_10 T_c20) = true := by decide +kernel
theorem w3_c20_10 : (iP4 P2 I_c20_10 T_c20).wf = true := by decide +kernel
theorem k3_c20_10 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P2 I_c20_10 T_c20) = true := by decide +kernel
theorem bx_c20_10 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_10.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_10.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_10 w0_c20_10 w1_c20_10 w2_c20_10 w3_c20_10 k0_c20_10 k1_c20_10 k2_c20_10 k3_c20_10 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_11 : Iv := ⟨(5/32), (3/16), (22439/100000), (1633/5000), (27681/100000), (18563/10000), (83699/50000), (88049/50000), (11/64)⟩
theorem ok_c20_11 : okI P1 I_c20_11 = true := by decide +kernel
theorem w0_c20_11 : (iP1 P1 I_c20_11 T_c20).wf = true := by decide +kernel
theorem k0_c20_11 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P1 I_c20_11 T_c20) = true := by decide +kernel
theorem w1_c20_11 : (iP2 P1 I_c20_11 T_c20).wf = true := by decide +kernel
theorem k1_c20_11 : check (.cut 2 .leaf .leaf) (iP2 P1 I_c20_11 T_c20) = true := by decide +kernel
theorem w2_c20_11 : (iP3 P1 I_c20_11 T_c20).wf = true := by decide +kernel
theorem k2_c20_11 : check (.cut 2 .leaf .leaf) (iP3 P1 I_c20_11 T_c20) = true := by decide +kernel
theorem w3_c20_11 : (iP4 P1 I_c20_11 T_c20).wf = true := by decide +kernel
theorem k3_c20_11 : check (.cut 2 .leaf .leaf) (iP4 P1 I_c20_11 T_c20) = true := by decide +kernel
theorem bx_c20_11 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_11.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_11.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_11 w0_c20_11 w1_c20_11 w2_c20_11 w3_c20_11 k0_c20_11 k1_c20_11 k2_c20_11 k3_c20_11 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_12 : Iv := ⟨(5/32), (11/64), (872/3125), (7173/20000), (6393/20000), (18563/10000), (176099/100000), (723/400), (21/128)⟩
theorem ok_c20_12 : okI P2 I_c20_12 = true := by decide +kernel
theorem w0_c20_12 : (iP1 P2 I_c20_12 T_c20).wf = true := by decide +kernel
theorem k0_c20_12 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_c20_12 T_c20) = true := by decide +kernel
theorem w1_c20_12 : (iP2 P2 I_c20_12 T_c20).wf = true := by decide +kernel
theorem k1_c20_12 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_c20_12 T_c20) = true := by decide +kernel
theorem w2_c20_12 : (iP3 P2 I_c20_12 T_c20).wf = true := by decide +kernel
theorem k2_c20_12 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P2 I_c20_12 T_c20) = true := by decide +kernel
theorem w3_c20_12 : (iP4 P2 I_c20_12 T_c20).wf = true := by decide +kernel
theorem k3_c20_12 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P2 I_c20_12 T_c20) = true := by decide +kernel
theorem bx_c20_12 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_12.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_12.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_12 w0_c20_12 w1_c20_12 w2_c20_12 w3_c20_12 k0_c20_12 k1_c20_12 k2_c20_12 k3_c20_12 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_13 : Iv := ⟨(11/64), (3/16), (3031/10000), (4821/12500), (17263/50000), (176099/100000), (83699/50000), (171653/100000), (23/128)⟩
theorem ok_c20_13 : okI P2 I_c20_13 = true := by decide +kernel
theorem w0_c20_13 : (iP1 P2 I_c20_13 T_c20).wf = true := by decide +kernel
theorem k0_c20_13 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_c20_13 T_c20) = true := by decide +kernel
theorem w1_c20_13 : (iP2 P2 I_c20_13 T_c20).wf = true := by decide +kernel
theorem k1_c20_13 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_c20_13 T_c20) = true := by decide +kernel
theorem w2_c20_13 : (iP3 P2 I_c20_13 T_c20).wf = true := by decide +kernel
theorem k2_c20_13 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P2 I_c20_13 T_c20) = true := by decide +kernel
theorem w3_c20_13 : (iP4 P2 I_c20_13 T_c20).wf = true := by decide +kernel
theorem k3_c20_13 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P2 I_c20_13 T_c20) = true := by decide +kernel
theorem bx_c20_13 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_13.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_13.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_13 w0_c20_13 w1_c20_13 w2_c20_13 w3_c20_13 k0_c20_13 k1_c20_13 k2_c20_13 k3_c20_13 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_14 : Iv := ⟨(3/16), (1/4), (1319/5000), (41541/100000), (34249/100000), (83699/50000), (13863/10000), (75991/50000), (7/32)⟩
theorem ok_c20_14 : okI P1 I_c20_14 = true := by decide +kernel
theorem w0_c20_14 : (iP1 P1 I_c20_14 T_c20).wf = true := by decide +kernel
theorem k0_c20_14 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P1 I_c20_14 T_c20) = true := by decide +kernel
theorem w1_c20_14 : (iP2 P1 I_c20_14 T_c20).wf = true := by decide +kernel
theorem k1_c20_14 : check (.cut 2 .leaf .leaf) (iP2 P1 I_c20_14 T_c20) = true := by decide +kernel
theorem w2_c20_14 : (iP3 P1 I_c20_14 T_c20).wf = true := by decide +kernel
theorem k2_c20_14 : check (.cut 2 .leaf .leaf) (iP3 P1 I_c20_14 T_c20) = true := by decide +kernel
theorem w3_c20_14 : (iP4 P1 I_c20_14 T_c20).wf = true := by decide +kernel
theorem k3_c20_14 : check (.cut 2 .leaf .leaf) (iP4 P1 I_c20_14 T_c20) = true := by decide +kernel
theorem bx_c20_14 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_14.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_14.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_14 w0_c20_14 w1_c20_14 w2_c20_14 w3_c20_14 k0_c20_14 k1_c20_14 k2_c20_14 k3_c20_14 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_15 : Iv := ⟨(3/16), (7/32), (1633/5000), (10941/25000), (38367/100000), (83699/50000), (151983/100000), (159393/100000), (13/64)⟩
theorem ok_c20_15 : okI P2 I_c20_15 = true := by decide +kernel
theorem w0_c20_15 : (iP1 P2 I_c20_15 T_c20).wf = true := by decide +kernel
theorem k0_c20_15 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_c20_15 T_c20) = true := by decide +kernel
theorem w1_c20_15 : (iP2 P2 I_c20_15 T_c20).wf = true := by decide +kernel
theorem k1_c20_15 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_c20_15 T_c20) = true := by decide +kernel
theorem w2_c20_15 : (iP3 P2 I_c20_15 T_c20).wf = true := by decide +kernel
theorem k2_c20_15 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P2 I_c20_15 T_c20) = true := by decide +kernel
theorem w3_c20_15 : (iP4 P2 I_c20_15 T_c20).wf = true := by decide +kernel
theorem k3_c20_15 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) .leaf) (iP4 P2 I_c20_15 T_c20) = true := by decide +kernel
theorem bx_c20_15 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_15.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_15.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_15 w0_c20_15 w1_c20_15 w2_c20_15 w3_c20_15 k0_c20_15 k1_c20_15 k2_c20_15 k3_c20_15 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_16 : Iv := ⟨(7/32), (1/4), (37199/100000), (1522/3125), (21559/50000), (151983/100000), (13863/10000), (145083/100000), (15/64)⟩
theorem ok_c20_16 : okI P2 I_c20_16 = true := by decide +kernel
theorem w0_c20_16 : (iP1 P2 I_c20_16 T_c20).wf = true := by decide +kernel
theorem k0_c20_16 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_c20_16 T_c20) = true := by decide +kernel
theorem w1_c20_16 : (iP2 P2 I_c20_16 T_c20).wf = true := by decide +kernel
theorem k1_c20_16 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_c20_16 T_c20) = true := by decide +kernel
theorem w2_c20_16 : (iP3 P2 I_c20_16 T_c20).wf = true := by decide +kernel
theorem k2_c20_16 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P2 I_c20_16 T_c20) = true := by decide +kernel
theorem w3_c20_16 : (iP4 P2 I_c20_16 T_c20).wf = true := by decide +kernel
theorem k3_c20_16 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P2 I_c20_16 T_c20) = true := by decide +kernel
theorem bx_c20_16 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_16.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_16.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_16 w0_c20_16 w1_c20_16 w2_c20_16 w3_c20_16 k0_c20_16 k1_c20_16 k2_c20_16 k3_c20_16 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_17 : Iv := ⟨(1/4), (9/32), (1353/4000), (22851/50000), (39941/100000), (13863/10000), (31713/25000), (66283/50000), (17/64)⟩
theorem ok_c20_17 : okI P1 I_c20_17 = true := by decide +kernel
theorem w0_c20_17 : (iP1 P1 I_c20_17 T_c20).wf = true := by decide +kernel
theorem k0_c20_17 : check (.cut 2 .leaf .leaf) (iP1 P1 I_c20_17 T_c20) = true := by decide +kernel
theorem w1_c20_17 : (iP2 P1 I_c20_17 T_c20).wf = true := by decide +kernel
theorem k1_c20_17 : check (.cut 2 .leaf .leaf) (iP2 P1 I_c20_17 T_c20) = true := by decide +kernel
theorem w2_c20_17 : (iP3 P1 I_c20_17 T_c20).wf = true := by decide +kernel
theorem k2_c20_17 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P1 I_c20_17 T_c20) = true := by decide +kernel
theorem w3_c20_17 : (iP4 P1 I_c20_17 T_c20).wf = true := by decide +kernel
theorem k3_c20_17 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P1 I_c20_17 T_c20) = true := by decide +kernel
theorem bx_c20_17 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_17.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_17.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_17 w0_c20_17 w1_c20_17 w2_c20_17 w3_c20_17 k0_c20_17 k1_c20_17 k2_c20_17 k3_c20_17 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_18 : Iv := ⟨(9/32), (5/16), (37349/100000), (22663/50000), (20709/50000), (31713/25000), (29079/25000), (30361/25000), (19/64)⟩
theorem ok_c20_18 : okI P5 I_c20_18 = true := by decide +kernel
theorem w0_c20_18 : (iP1 P5 I_c20_18 T_c20).wf = true := by decide +kernel
theorem k0_c20_18 : check (.cut 2 .leaf .leaf) (iP1 P5 I_c20_18 T_c20) = true := by decide +kernel
theorem w1_c20_18 : (iP2 P5 I_c20_18 T_c20).wf = true := by decide +kernel
theorem k1_c20_18 : check .leaf (iP2 P5 I_c20_18 T_c20) = true := by decide +kernel
theorem w2_c20_18 : (iP3 P5 I_c20_18 T_c20).wf = true := by decide +kernel
theorem k2_c20_18 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P5 I_c20_18 T_c20) = true := by decide +kernel
theorem w3_c20_18 : (iP4 P5 I_c20_18 T_c20).wf = true := by decide +kernel
theorem k3_c20_18 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P5 I_c20_18 T_c20) = true := by decide +kernel
theorem bx_c20_18 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_18.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_18.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_18 w0_c20_18 w1_c20_18 w2_c20_18 w3_c20_18 k0_c20_18 k1_c20_18 k2_c20_18 k3_c20_18 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_19 : Iv := ⟨(9/32), (5/16), (41613/100000), (49697/100000), (22869/50000), (31713/25000), (29079/25000), (30361/25000), (19/64)⟩
theorem ok_c20_19 : okI P6 I_c20_19 = true := by decide +kernel
theorem w0_c20_19 : (iP1 P6 I_c20_19 T_c20).wf = true := by decide +kernel
theorem k0_c20_19 : check (.cut 2 .leaf .leaf) (iP1 P6 I_c20_19 T_c20) = true := by decide +kernel
theorem w1_c20_19 : (iP2 P6 I_c20_19 T_c20).wf = true := by decide +kernel
theorem k1_c20_19 : check (.cut 2 .leaf .leaf) (iP2 P6 I_c20_19 T_c20) = true := by decide +kernel
theorem w2_c20_19 : (iP3 P6 I_c20_19 T_c20).wf = true := by decide +kernel
theorem k2_c20_19 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P6 I_c20_19 T_c20) = true := by decide +kernel
theorem w3_c20_19 : (iP4 P6 I_c20_19 T_c20).wf = true := by decide +kernel
theorem k3_c20_19 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P6 I_c20_19 T_c20) = true := by decide +kernel
theorem bx_c20_19 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_19.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_19.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_19 w0_c20_19 w1_c20_19 w2_c20_19 w3_c20_19 k0_c20_19 k1_c20_19 k2_c20_19 k3_c20_19 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_20 : Iv := ⟨(5/16), (11/32), (20377/50000), (9301/20000), (5459/12500), (29079/25000), (21357/20000), (22287/20000), (21/64)⟩
theorem ok_c20_20 : okI P9 I_c20_20 = true := by decide +kernel
theorem w0_c20_20 : (iP1 P9 I_c20_20 T_c20).wf = true := by decide +kernel
theorem k0_c20_20 : check (.cut 2 .leaf .leaf) (iP1 P9 I_c20_20 T_c20) = true := by decide +kernel
theorem w1_c20_20 : (iP2 P9 I_c20_20 T_c20).wf = true := by decide +kernel
theorem k1_c20_20 : check .leaf (iP2 P9 I_c20_20 T_c20) = true := by decide +kernel
theorem w2_c20_20 : (iP3 P9 I_c20_20 T_c20).wf = true := by decide +kernel
theorem k2_c20_20 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P9 I_c20_20 T_c20) = true := by decide +kernel
theorem w3_c20_20 : (iP4 P9 I_c20_20 T_c20).wf = true := by decide +kernel
theorem k3_c20_20 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P9 I_c20_20 T_c20) = true := by decide +kernel
theorem bx_c20_20 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P9.lo:ℝ) ≤ l) (hi : l ≤ (P9.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_20.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_20.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_20 w0_c20_20 w1_c20_20 w2_c20_20 w3_c20_20 k0_c20_20 k1_c20_20 k2_c20_20 k3_c20_20 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_21 : Iv := ⟨(5/16), (11/32), (21533/50000), (9781/20000), (4603/10000), (29079/25000), (21357/20000), (22287/20000), (21/64)⟩
theorem ok_c20_21 : okI P10 I_c20_21 = true := by decide +kernel
theorem w0_c20_21 : (iP1 P10 I_c20_21 T_c20).wf = true := by decide +kernel
theorem k0_c20_21 : check (.cut 2 .leaf .leaf) (iP1 P10 I_c20_21 T_c20) = true := by decide +kernel
theorem w1_c20_21 : (iP2 P10 I_c20_21 T_c20).wf = true := by decide +kernel
theorem k1_c20_21 : check .leaf (iP2 P10 I_c20_21 T_c20) = true := by decide +kernel
theorem w2_c20_21 : (iP3 P10 I_c20_21 T_c20).wf = true := by decide +kernel
theorem k2_c20_21 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP3 P10 I_c20_21 T_c20) = true := by decide +kernel
theorem w3_c20_21 : (iP4 P10 I_c20_21 T_c20).wf = true := by decide +kernel
theorem k3_c20_21 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP4 P10 I_c20_21 T_c20) = true := by decide +kernel
theorem bx_c20_21 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P10.lo:ℝ) ≤ l) (hi : l ≤ (P10.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_21.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_21.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_21 w0_c20_21 w1_c20_21 w2_c20_21 w3_c20_21 k0_c20_21 k1_c20_21 k2_c20_21 k3_c20_21 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_22 : Iv := ⟨(11/32), (3/8), (22023/50000), (52361/100000), (12073/25000), (21357/20000), (24521/25000), (51169/50000), (23/64)⟩
theorem ok_c20_22 : okI P5 I_c20_22 = true := by decide +kernel
theorem w0_c20_22 : (iP1 P5 I_c20_22 T_c20).wf = true := by decide +kernel
theorem k0_c20_22 : check (.cut 2 .leaf .leaf) (iP1 P5 I_c20_22 T_c20) = true := by decide +kernel
theorem w1_c20_22 : (iP2 P5 I_c20_22 T_c20).wf = true := by decide +kernel
theorem k1_c20_22 : check .leaf (iP2 P5 I_c20_22 T_c20) = true := by decide +kernel
theorem w2_c20_22 : (iP3 P5 I_c20_22 T_c20).wf = true := by decide +kernel
theorem k2_c20_22 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P5 I_c20_22 T_c20) = true := by decide +kernel
theorem w3_c20_22 : (iP4 P5 I_c20_22 T_c20).wf = true := by decide +kernel
theorem k3_c20_22 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP4 P5 I_c20_22 T_c20) = true := by decide +kernel
theorem bx_c20_22 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_22.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_22.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_22 w0_c20_22 w1_c20_22 w2_c20_22 w3_c20_22 k0_c20_22 k1_c20_22 k2_c20_22 k3_c20_22 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_23 : Iv := ⟨(5/16), (21/64), (22663/50000), (51637/100000), (12133/25000), (29079/25000), (111437/100000), (22769/20000), (41/128)⟩
theorem ok_c20_23 : okI P6 I_c20_23 = true := by decide +kernel
theorem w0_c20_23 : (iP1 P6 I_c20_23 T_c20).wf = true := by decide +kernel
theorem k0_c20_23 : check (.cut 2 .leaf .leaf) (iP1 P6 I_c20_23 T_c20) = true := by decide +kernel
theorem w1_c20_23 : (iP2 P6 I_c20_23 T_c20).wf = true := by decide +kernel
theorem k1_c20_23 : check (.cut 2 .leaf .leaf) (iP2 P6 I_c20_23 T_c20) = true := by decide +kernel
theorem w2_c20_23 : (iP3 P6 I_c20_23 T_c20).wf = true := by decide +kernel
theorem k2_c20_23 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P6 I_c20_23 T_c20) = true := by decide +kernel
theorem w3_c20_23 : (iP4 P6 I_c20_23 T_c20).wf = true := by decide +kernel
theorem k3_c20_23 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP4 P6 I_c20_23 T_c20) = true := by decide +kernel
theorem bx_c20_23 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_23.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_23.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_23 w0_c20_23 w1_c20_23 w2_c20_23 w3_c20_23 k0_c20_23 k1_c20_23 k2_c20_23 k3_c20_23 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_24 : Iv := ⟨(21/64), (11/32), (47131/100000), (53539/100000), (12597/25000), (111437/100000), (21357/20000), (54541/50000), (43/128)⟩
theorem ok_c20_24 : okI P6 I_c20_24 = true := by decide +kernel
theorem w0_c20_24 : (iP1 P6 I_c20_24 T_c20).wf = true := by decide +kernel
theorem k0_c20_24 : check (.cut 2 .leaf .leaf) (iP1 P6 I_c20_24 T_c20) = true := by decide +kernel
theorem w1_c20_24 : (iP2 P6 I_c20_24 T_c20).wf = true := by decide +kernel
theorem k1_c20_24 : check (.cut 2 .leaf .leaf) (iP2 P6 I_c20_24 T_c20) = true := by decide +kernel
theorem w2_c20_24 : (iP3 P6 I_c20_24 T_c20).wf = true := by decide +kernel
theorem k2_c20_24 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P6 I_c20_24 T_c20) = true := by decide +kernel
theorem w3_c20_24 : (iP4 P6 I_c20_24 T_c20).wf = true := by decide +kernel
theorem k3_c20_24 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P6 I_c20_24 T_c20) = true := by decide +kernel
theorem bx_c20_24 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_24.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_24.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_24 w0_c20_24 w1_c20_24 w2_c20_24 w3_c20_24 k0_c20_24 k1_c20_24 k2_c20_24 k3_c20_24 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_25 : Iv := ⟨(11/32), (3/8), (9781/20000), (5483/10000), (51913/100000), (21357/20000), (24521/25000), (51169/50000), (23/64)⟩
theorem ok_c20_25 : okI P7 I_c20_25 = true := by decide +kernel
theorem w0_c20_25 : (iP1 P7 I_c20_25 T_c20).wf = true := by decide +kernel
theorem k0_c20_25 : check (.cut 2 .leaf .leaf) (iP1 P7 I_c20_25 T_c20) = true := by decide +kernel
theorem w1_c20_25 : (iP2 P7 I_c20_25 T_c20).wf = true := by decide +kernel
theorem k1_c20_25 : check .leaf (iP2 P7 I_c20_25 T_c20) = true := by decide +kernel
theorem w2_c20_25 : (iP3 P7 I_c20_25 T_c20).wf = true := by decide +kernel
theorem k2_c20_25 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP3 P7 I_c20_25 T_c20) = true := by decide +kernel
theorem w3_c20_25 : (iP4 P7 I_c20_25 T_c20).wf = true := by decide +kernel
theorem k3_c20_25 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP4 P7 I_c20_25 T_c20) = true := by decide +kernel
theorem bx_c20_25 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P7.lo:ℝ) ≤ l) (hi : l ≤ (P7.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_25.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_25.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_25 w0_c20_25 w1_c20_25 w2_c20_25 w3_c20_25 k0_c20_25 k1_c20_25 k2_c20_25 k3_c20_25 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_26 : Iv := ⟨(11/32), (3/8), (51249/100000), (28619/50000), (5429/10000), (21357/20000), (24521/25000), (51169/50000), (23/64)⟩
theorem ok_c20_26 : okI P8 I_c20_26 = true := by decide +kernel
theorem w0_c20_26 : (iP1 P8 I_c20_26 T_c20).wf = true := by decide +kernel
theorem k0_c20_26 : check (.cut 2 .leaf .leaf) (iP1 P8 I_c20_26 T_c20) = true := by decide +kernel
theorem w1_c20_26 : (iP2 P8 I_c20_26 T_c20).wf = true := by decide +kernel
theorem k1_c20_26 : check .leaf (iP2 P8 I_c20_26 T_c20) = true := by decide +kernel
theorem w2_c20_26 : (iP3 P8 I_c20_26 T_c20).wf = true := by decide +kernel
theorem k2_c20_26 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf))) (iP3 P8 I_c20_26 T_c20) = true := by decide +kernel
theorem w3_c20_26 : (iP4 P8 I_c20_26 T_c20).wf = true := by decide +kernel
theorem k3_c20_26 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P8 I_c20_26 T_c20) = true := by decide +kernel
theorem bx_c20_26 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_26.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_26.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_26 w0_c20_26 w1_c20_26 w2_c20_26 w3_c20_26 k0_c20_26 k1_c20_26 k2_c20_26 k3_c20_26 M lo hi Y0 he0 he1 x0 x1 hr hw
end FPL.Disp.Mixed.Window
