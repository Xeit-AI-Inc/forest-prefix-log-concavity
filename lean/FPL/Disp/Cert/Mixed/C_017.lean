import FPL.Disp.Mixed.Data

/-!
# 5.6(b) (computation) on [1.61, 2.51], part 017

Kernel checks of cells of the certificate of `FPL/Disp/Mixed/Window.lean`: on each cell four polynomials are positive.

S is claimed, not established.
-/

namespace FPL.Disp.Mixed.Window
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
def I_a30_19 : Iv := ⟨(9/64), (5/32), (25439/100000), (33087/100000), (14669/50000), (196167/100000), (18563/10000), (95379/50000), (19/128)⟩
theorem ok_a30_19 : okI P2 I_a30_19 = true := by decide +kernel
theorem w0_a30_19 : (iP1 P2 I_a30_19 T_a30).wf = true := by decide +kernel
theorem k0_a30_19 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_a30_19 T_a30) = true := by decide +kernel
theorem w1_a30_19 : (iP2 P2 I_a30_19 T_a30).wf = true := by decide +kernel
theorem k1_a30_19 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_a30_19 T_a30) = true := by decide +kernel
theorem w2_a30_19 : (iP3 P2 I_a30_19 T_a30).wf = true := by decide +kernel
theorem k2_a30_19 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P2 I_a30_19 T_a30) = true := by decide +kernel
theorem w3_a30_19 : (iP4 P2 I_a30_19 T_a30).wf = true := by decide +kernel
theorem k3_a30_19 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P2 I_a30_19 T_a30) = true := by decide +kernel
theorem bx_a30_19 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_19.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_19.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_19 w0_a30_19 w1_a30_19 w2_a30_19 w3_a30_19 k0_a30_19 k1_a30_19 k2_a30_19 k3_a30_19 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_20 : Iv := ⟨(5/32), (3/16), (22439/100000), (1633/5000), (27681/100000), (18563/10000), (83699/50000), (88049/50000), (11/64)⟩
theorem ok_a30_20 : okI P1 I_a30_20 = true := by decide +kernel
theorem w0_a30_20 : (iP1 P1 I_a30_20 T_a30).wf = true := by decide +kernel
theorem k0_a30_20 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P1 I_a30_20 T_a30) = true := by decide +kernel
theorem w1_a30_20 : (iP2 P1 I_a30_20 T_a30).wf = true := by decide +kernel
theorem k1_a30_20 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P1 I_a30_20 T_a30) = true := by decide +kernel
theorem w2_a30_20 : (iP3 P1 I_a30_20 T_a30).wf = true := by decide +kernel
theorem k2_a30_20 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P1 I_a30_20 T_a30) = true := by decide +kernel
theorem w3_a30_20 : (iP4 P1 I_a30_20 T_a30).wf = true := by decide +kernel
theorem k3_a30_20 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P1 I_a30_20 T_a30) = true := by decide +kernel
theorem bx_a30_20 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_20.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_20.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_20 w0_a30_20 w1_a30_20 w2_a30_20 w3_a30_20 k0_a30_20 k1_a30_20 k2_a30_20 k3_a30_20 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_21 : Iv := ⟨(5/32), (3/16), (872/3125), (4821/12500), (1669/5000), (18563/10000), (83699/50000), (88049/50000), (11/64)⟩
theorem ok_a30_21 : okI P2 I_a30_21 = true := by decide +kernel
theorem w0_a30_21 : (iP1 P2 I_a30_21 T_a30).wf = true := by decide +kernel
theorem k0_a30_21 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_a30_21 T_a30) = true := by decide +kernel
theorem w1_a30_21 : (iP2 P2 I_a30_21 T_a30).wf = true := by decide +kernel
theorem k1_a30_21 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_a30_21 T_a30) = true := by decide +kernel
theorem w2_a30_21 : (iP3 P2 I_a30_21 T_a30).wf = true := by decide +kernel
theorem k2_a30_21 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P2 I_a30_21 T_a30) = true := by decide +kernel
theorem w3_a30_21 : (iP4 P2 I_a30_21 T_a30).wf = true := by decide +kernel
theorem k3_a30_21 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P2 I_a30_21 T_a30) = true := by decide +kernel
theorem bx_a30_21 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_21.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_21.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_21 w0_a30_21 w1_a30_21 w2_a30_21 w3_a30_21 k0_a30_21 k1_a30_21 k2_a30_21 k3_a30_21 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_22 : Iv := ⟨(3/16), (1/4), (1319/5000), (41541/100000), (34249/100000), (83699/50000), (13863/10000), (75991/50000), (7/32)⟩
theorem ok_a30_22 : okI P1 I_a30_22 = true := by decide +kernel
theorem w0_a30_22 : (iP1 P1 I_a30_22 T_a30).wf = true := by decide +kernel
theorem k0_a30_22 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P1 I_a30_22 T_a30) = true := by decide +kernel
theorem w1_a30_22 : (iP2 P1 I_a30_22 T_a30).wf = true := by decide +kernel
theorem k1_a30_22 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P1 I_a30_22 T_a30) = true := by decide +kernel
theorem w2_a30_22 : (iP3 P1 I_a30_22 T_a30).wf = true := by decide +kernel
theorem k2_a30_22 : check (.cut 2 .leaf .leaf) (iP3 P1 I_a30_22 T_a30) = true := by decide +kernel
theorem w3_a30_22 : (iP4 P1 I_a30_22 T_a30).wf = true := by decide +kernel
theorem k3_a30_22 : check (.cut 2 .leaf .leaf) (iP4 P1 I_a30_22 T_a30) = true := by decide +kernel
theorem bx_a30_22 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_22.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_22.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_22 w0_a30_22 w1_a30_22 w2_a30_22 w3_a30_22 k0_a30_22 k1_a30_22 k2_a30_22 k3_a30_22 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_23 : Iv := ⟨(3/16), (7/32), (1633/5000), (10941/25000), (38367/100000), (83699/50000), (151983/100000), (159393/100000), (13/64)⟩
theorem ok_a30_23 : okI P2 I_a30_23 = true := by decide +kernel
theorem w0_a30_23 : (iP1 P2 I_a30_23 T_a30).wf = true := by decide +kernel
theorem k0_a30_23 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_a30_23 T_a30) = true := by decide +kernel
theorem w1_a30_23 : (iP2 P2 I_a30_23 T_a30).wf = true := by decide +kernel
theorem k1_a30_23 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_a30_23 T_a30) = true := by decide +kernel
theorem w2_a30_23 : (iP3 P2 I_a30_23 T_a30).wf = true := by decide +kernel
theorem k2_a30_23 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P2 I_a30_23 T_a30) = true := by decide +kernel
theorem w3_a30_23 : (iP4 P2 I_a30_23 T_a30).wf = true := by decide +kernel
theorem k3_a30_23 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P2 I_a30_23 T_a30) = true := by decide +kernel
theorem bx_a30_23 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_23.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_23.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_23 w0_a30_23 w1_a30_23 w2_a30_23 w3_a30_23 k0_a30_23 k1_a30_23 k2_a30_23 k3_a30_23 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_24 : Iv := ⟨(7/32), (1/4), (37199/100000), (1522/3125), (21559/50000), (151983/100000), (13863/10000), (145083/100000), (15/64)⟩
theorem ok_a30_24 : okI P2 I_a30_24 = true := by decide +kernel
theorem w0_a30_24 : (iP1 P2 I_a30_24 T_a30).wf = true := by decide +kernel
theorem k0_a30_24 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_a30_24 T_a30) = true := by decide +kernel
theorem w1_a30_24 : (iP2 P2 I_a30_24 T_a30).wf = true := by decide +kernel
theorem k1_a30_24 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_a30_24 T_a30) = true := by decide +kernel
theorem w2_a30_24 : (iP3 P2 I_a30_24 T_a30).wf = true := by decide +kernel
theorem k2_a30_24 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P2 I_a30_24 T_a30) = true := by decide +kernel
theorem w3_a30_24 : (iP4 P2 I_a30_24 T_a30).wf = true := by decide +kernel
theorem k3_a30_24 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P2 I_a30_24 T_a30) = true := by decide +kernel
theorem bx_a30_24 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_24.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_24.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_24 w0_a30_24 w1_a30_24 w2_a30_24 w3_a30_24 k0_a30_24 k1_a30_24 k2_a30_24 k3_a30_24 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_25 : Iv := ⟨(1/4), (3/8), (1353/4000), (66333/100000), (10279/20000), (13863/10000), (24521/25000), (58157/50000), (5/16)⟩
theorem ok_a30_25 : okI P0 I_a30_25 = true := by decide +kernel
theorem w0_a30_25 : (iP1 P0 I_a30_25 T_a30).wf = true := by decide +kernel
theorem k0_a30_25 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_a30_25 T_a30) = true := by decide +kernel
theorem w1_a30_25 : (iP2 P0 I_a30_25 T_a30).wf = true := by decide +kernel
theorem k1_a30_25 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 1 (.cut 1 (.cut 1 .leaf .leaf) .leaf) .leaf) (.cut 1 (.cut 1 .leaf .leaf) .leaf))) .leaf) .leaf) (iP2 P0 I_a30_25 T_a30) = true := by decide +kernel
theorem w2_a30_25 : (iP3 P0 I_a30_25 T_a30).wf = true := by decide +kernel
theorem k2_a30_25 : check (.cut 2 .leaf .leaf) (iP3 P0 I_a30_25 T_a30) = true := by decide +kernel
theorem w3_a30_25 : (iP4 P0 I_a30_25 T_a30).wf = true := by decide +kernel
theorem k3_a30_25 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 1 (.cut 1 .leaf .leaf) .leaf) (.cut 1 (.cut 1 .leaf .leaf) .leaf))) .leaf) .leaf) (iP4 P0 I_a30_25 T_a30) = true := by decide +kernel
theorem bx_a30_25 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_25.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_25.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_25 w0_a30_25 w1_a30_25 w2_a30_25 w3_a30_25 k0_a30_25 k1_a30_25 k2_a30_25 k3_a30_25 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_26 : Iv := ⟨(3/8), (1/2), (23617/50000), (40657/50000), (1643/2500), (24521/25000), (13863/20000), (82667/100000), (7/16)⟩
theorem ok_a30_26 : okI P0 I_a30_26 = true := by decide +kernel
theorem w0_a30_26 : (iP1 P0 I_a30_26 T_a30).wf = true := by decide +kernel
theorem k0_a30_26 : check (.cut 2 .leaf .leaf) (iP1 P0 I_a30_26 T_a30) = true := by decide +kernel
theorem w1_a30_26 : (iP2 P0 I_a30_26 T_a30).wf = true := by decide +kernel
theorem k1_a30_26 : check (.cut 2 .leaf .leaf) (iP2 P0 I_a30_26 T_a30) = true := by decide +kernel
theorem w2_a30_26 : (iP3 P0 I_a30_26 T_a30).wf = true := by decide +kernel
theorem k2_a30_26 : check .leaf (iP3 P0 I_a30_26 T_a30) = true := by decide +kernel
theorem w3_a30_26 : (iP4 P0 I_a30_26 T_a30).wf = true := by decide +kernel
theorem k3_a30_26 : check (.cut 2 .leaf .leaf) (iP4 P0 I_a30_26 T_a30) = true := by decide +kernel
theorem bx_a30_26 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_26.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_26.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_26 w0_a30_26 w1_a30_26 w2_a30_26 w3_a30_26 k0_a30_26 k1_a30_26 k2_a30_26 k3_a30_26 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_27 : Iv := ⟨(1/2), (5/8), (11811/20000), (76401/100000), (13621/20000), (13863/20000), (47001/100000), (1798/3125), (9/16)⟩
theorem ok_a30_27 : okI P5 I_a30_27 = true := by decide +kernel
theorem w0_a30_27 : (iP1 P5 I_a30_27 T_a30).wf = true := by decide +kernel
theorem k0_a30_27 : check .leaf (iP1 P5 I_a30_27 T_a30) = true := by decide +kernel
theorem w1_a30_27 : (iP2 P5 I_a30_27 T_a30).wf = true := by decide +kernel
theorem k1_a30_27 : check .leaf (iP2 P5 I_a30_27 T_a30) = true := by decide +kernel
theorem w2_a30_27 : (iP3 P5 I_a30_27 T_a30).wf = true := by decide +kernel
theorem k2_a30_27 : check (.cut 2 .leaf .leaf) (iP3 P5 I_a30_27 T_a30) = true := by decide +kernel
theorem w3_a30_27 : (iP4 P5 I_a30_27 T_a30).wf = true := by decide +kernel
theorem k3_a30_27 : check (.cut 2 .leaf .leaf) (iP4 P5 I_a30_27 T_a30) = true := by decide +kernel
theorem bx_a30_27 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_27.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_27.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_27 w0_a30_27 w1_a30_27 w2_a30_27 w3_a30_27 k0_a30_27 k1_a30_27 k2_a30_27 k3_a30_27 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_28 : Iv := ⟨(1/2), (5/8), (32551/50000), (16549/20000), (74313/100000), (13863/20000), (47001/100000), (1798/3125), (9/16)⟩
theorem ok_a30_28 : okI P6 I_a30_28 = true := by decide +kernel
theorem w0_a30_28 : (iP1 P6 I_a30_28 T_a30).wf = true := by decide +kernel
theorem k0_a30_28 : check .leaf (iP1 P6 I_a30_28 T_a30) = true := by decide +kernel
theorem w1_a30_28 : (iP2 P6 I_a30_28 T_a30).wf = true := by decide +kernel
theorem k1_a30_28 : check .leaf (iP2 P6 I_a30_28 T_a30) = true := by decide +kernel
theorem w2_a30_28 : (iP3 P6 I_a30_28 T_a30).wf = true := by decide +kernel
theorem k2_a30_28 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P6 I_a30_28 T_a30) = true := by decide +kernel
theorem w3_a30_28 : (iP4 P6 I_a30_28 T_a30).wf = true := by decide +kernel
theorem k3_a30_28 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P6 I_a30_28 T_a30) = true := by decide +kernel
theorem bx_a30_28 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_28.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_28.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_28 w0_a30_28 w1_a30_28 w2_a30_28 w3_a30_28 k0_a30_28 k1_a30_28 k2_a30_28 k3_a30_28 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_29 : Iv := ⟨(1/2), (9/16), (70803/100000), (2201/2500), (39897/50000), (13863/20000), (57537/100000), (15813/25000), (17/32)⟩
theorem ok_a30_29 : okI P2 I_a30_29 = true := by decide +kernel
theorem w0_a30_29 : (iP1 P2 I_a30_29 T_a30).wf = true := by decide +kernel
theorem k0_a30_29 : check .leaf (iP1 P2 I_a30_29 T_a30) = true := by decide +kernel
theorem w1_a30_29 : (iP2 P2 I_a30_29 T_a30).wf = true := by decide +kernel
theorem k1_a30_29 : check .leaf (iP2 P2 I_a30_29 T_a30) = true := by decide +kernel
theorem w2_a30_29 : (iP3 P2 I_a30_29 T_a30).wf = true := by decide +kernel
theorem k2_a30_29 : check .leaf (iP3 P2 I_a30_29 T_a30) = true := by decide +kernel
theorem w3_a30_29 : (iP4 P2 I_a30_29 T_a30).wf = true := by decide +kernel
theorem k3_a30_29 : check .leaf (iP4 P2 I_a30_29 T_a30) = true := by decide +kernel
theorem bx_a30_29 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_29.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_29.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_29 w0_a30_29 w1_a30_29 w2_a30_29 w3_a30_29 k0_a30_29 k1_a30_29 k2_a30_29 k3_a30_29 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_30 : Iv := ⟨(9/16), (5/8), (9619/12500), (94341/100000), (43013/50000), (57537/100000), (47001/100000), (52129/100000), (19/32)⟩
theorem ok_a30_30 : okI P2 I_a30_30 = true := by decide +kernel
theorem w0_a30_30 : (iP1 P2 I_a30_30 T_a30).wf = true := by decide +kernel
theorem k0_a30_30 : check .leaf (iP1 P2 I_a30_30 T_a30) = true := by decide +kernel
theorem w1_a30_30 : (iP2 P2 I_a30_30 T_a30).wf = true := by decide +kernel
theorem k1_a30_30 : check .leaf (iP2 P2 I_a30_30 T_a30) = true := by decide +kernel
theorem w2_a30_30 : (iP3 P2 I_a30_30 T_a30).wf = true := by decide +kernel
theorem k2_a30_30 : check (.cut 2 .leaf .leaf) (iP3 P2 I_a30_30 T_a30) = true := by decide +kernel
theorem w3_a30_30 : (iP4 P2 I_a30_30 T_a30).wf = true := by decide +kernel
theorem k3_a30_30 : check (.cut 2 .leaf .leaf) (iP4 P2 I_a30_30 T_a30) = true := by decide +kernel
theorem bx_a30_30 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_30.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_30.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_30 w0_a30_30 w1_a30_30 w2_a30_30 w3_a30_30 k0_a30_30 k1_a30_30 k2_a30_30 k3_a30_30 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_31 : Iv := ⟨(5/8), (11/16), (34813/50000), (16321/20000), (18949/25000), (47001/100000), (3747/10000), (42121/100000), (21/32)⟩
theorem ok_a30_31 : okI P5 I_a30_31 = true := by decide +kernel
theorem w0_a30_31 : (iP1 P5 I_a30_31 T_a30).wf = true := by decide +kernel
theorem k0_a30_31 : check .leaf (iP1 P5 I_a30_31 T_a30) = true := by decide +kernel
theorem w1_a30_31 : (iP2 P5 I_a30_31 T_a30).wf = true := by decide +kernel
theorem k1_a30_31 : check .leaf (iP2 P5 I_a30_31 T_a30) = true := by decide +kernel
theorem w2_a30_31 : (iP3 P5 I_a30_31 T_a30).wf = true := by decide +kernel
theorem k2_a30_31 : check (.cut 2 .leaf .leaf) (iP3 P5 I_a30_31 T_a30) = true := by decide +kernel
theorem w3_a30_31 : (iP4 P5 I_a30_31 T_a30).wf = true := by decide +kernel
theorem k3_a30_31 : check (.cut 2 .leaf .leaf) (iP4 P5 I_a30_31 T_a30) = true := by decide +kernel
theorem bx_a30_31 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_31.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_31.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_31 w0_a30_31 w1_a30_31 w2_a30_31 w3_a30_31 k0_a30_31 k1_a30_31 k2_a30_31 k3_a30_31 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_32 : Iv := ⟨(11/16), (3/4), (1863/2500), (10819/12500), (40359/50000), (3747/10000), (28769/100000), (33023/100000), (23/32)⟩
theorem ok_a30_32 : okI P5 I_a30_32 = true := by decide +kernel
theorem w0_a30_32 : (iP1 P5 I_a30_32 T_a30).wf = true := by decide +kernel
theorem k0_a30_32 : check .leaf (iP1 P5 I_a30_32 T_a30) = true := by decide +kernel
theorem w1_a30_32 : (iP2 P5 I_a30_32 T_a30).wf = true := by decide +kernel
theorem k1_a30_32 : check .leaf (iP2 P5 I_a30_32 T_a30) = true := by decide +kernel
theorem w2_a30_32 : (iP3 P5 I_a30_32 T_a30).wf = true := by decide +kernel
theorem k2_a30_32 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P5 I_a30_32 T_a30) = true := by decide +kernel
theorem w3_a30_32 : (iP4 P5 I_a30_32 T_a30).wf = true := by decide +kernel
theorem k3_a30_32 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P5 I_a30_32 T_a30) = true := by decide +kernel
theorem bx_a30_32 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_32.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_32.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_32 w0_a30_32 w1_a30_32 w2_a30_32 w3_a30_32 k0_a30_32 k1_a30_32 k2_a30_32 k3_a30_32 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_33 : Iv := ⟨(5/8), (11/16), (76401/100000), (10621/12500), (80777/100000), (47001/100000), (3747/10000), (42121/100000), (21/32)⟩
theorem ok_a30_33 : okI P7 I_a30_33 = true := by decide +kernel
theorem w0_a30_33 : (iP1 P7 I_a30_33 T_a30).wf = true := by decide +kernel
theorem k0_a30_33 : check .leaf (iP1 P7 I_a30_33 T_a30) = true := by decide +kernel
theorem w1_a30_33 : (iP2 P7 I_a30_33 T_a30).wf = true := by decide +kernel
theorem k1_a30_33 : check .leaf (iP2 P7 I_a30_33 T_a30) = true := by decide +kernel
theorem w2_a30_33 : (iP3 P7 I_a30_33 T_a30).wf = true := by decide +kernel
theorem k2_a30_33 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P7 I_a30_33 T_a30) = true := by decide +kernel
theorem w3_a30_33 : (iP4 P7 I_a30_33 T_a30).wf = true := by decide +kernel
theorem k3_a30_33 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P7 I_a30_33 T_a30) = true := by decide +kernel
theorem bx_a30_33 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P7.lo:ℝ) ≤ l) (hi : l ≤ (P7.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_33.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_33.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_33 w0_a30_33 w1_a30_33 w2_a30_33 w3_a30_33 k0_a30_33 k1_a30_33 k2_a30_33 k3_a30_33 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_34 : Iv := ⟨(5/8), (21/32), (79623/100000), (85521/100000), (82617/100000), (47001/100000), (21061/50000), (4453/10000), (41/64)⟩
theorem ok_a30_34 : okI P8 I_a30_34 = true := by decide +kernel
theorem w0_a30_34 : (iP1 P8 I_a30_34 T_a30).wf = true := by decide +kernel
theorem k0_a30_34 : check .leaf (iP1 P8 I_a30_34 T_a30) = true := by decide +kernel
theorem w1_a30_34 : (iP2 P8 I_a30_34 T_a30).wf = true := by decide +kernel
theorem k1_a30_34 : check .leaf (iP2 P8 I_a30_34 T_a30) = true := by decide +kernel
theorem w2_a30_34 : (iP3 P8 I_a30_34 T_a30).wf = true := by decide +kernel
theorem k2_a30_34 : check (.cut 2 .leaf .leaf) (iP3 P8 I_a30_34 T_a30) = true := by decide +kernel
theorem w3_a30_34 : (iP4 P8 I_a30_34 T_a30).wf = true := by decide +kernel
theorem k3_a30_34 : check (.cut 2 .leaf .leaf) (iP4 P8 I_a30_34 T_a30) = true := by decide +kernel
theorem bx_a30_34 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_34.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_34.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_34 w0_a30_34 w1_a30_34 w2_a30_34 w3_a30_34 k0_a30_34 k1_a30_34 k2_a30_34 k3_a30_34 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_35 : Iv := ⟨(21/32), (11/16), (82331/100000), (88221/100000), (85321/100000), (21061/50000), (3747/10000), (4971/12500), (43/64)⟩
theorem ok_a30_35 : okI P8 I_a30_35 = true := by decide +kernel
theorem w0_a30_35 : (iP1 P8 I_a30_35 T_a30).wf = true := by decide +kernel
theorem k0_a30_35 : check .leaf (iP1 P8 I_a30_35 T_a30) = true := by decide +kernel
theorem w1_a30_35 : (iP2 P8 I_a30_35 T_a30).wf = true := by decide +kernel
theorem k1_a30_35 : check .leaf (iP2 P8 I_a30_35 T_a30) = true := by decide +kernel
theorem w2_a30_35 : (iP3 P8 I_a30_35 T_a30).wf = true := by decide +kernel
theorem k2_a30_35 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P8 I_a30_35 T_a30) = true := by decide +kernel
theorem w3_a30_35 : (iP4 P8 I_a30_35 T_a30).wf = true := by decide +kernel
theorem k3_a30_35 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P8 I_a30_35 T_a30) = true := by decide +kernel
theorem bx_a30_35 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_35.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_35.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_35 w0_a30_35 w1_a30_35 w2_a30_35 w3_a30_35 k0_a30_35 k1_a30_35 k2_a30_35 k3_a30_35 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_36 : Iv := ⟨(11/16), (23/32), (16321/20000), (5471/6250), (10577/12500), (3747/10000), (1321/4000), (35221/100000), (45/64)⟩
theorem ok_a30_36 : okI P7 I_a30_36 = true := by decide +kernel
theorem w0_a30_36 : (iP1 P7 I_a30_36 T_a30).wf = true := by decide +kernel
theorem k0_a30_36 : check .leaf (iP1 P7 I_a30_36 T_a30) = true := by decide +kernel
theorem w1_a30_36 : (iP2 P7 I_a30_36 T_a30).wf = true := by decide +kernel
theorem k1_a30_36 : check .leaf (iP2 P7 I_a30_36 T_a30) = true := by decide +kernel
theorem w2_a30_36 : (iP3 P7 I_a30_36 T_a30).wf = true := by decide +kernel
theorem k2_a30_36 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P7 I_a30_36 T_a30) = true := by decide +kernel
theorem w3_a30_36 : (iP4 P7 I_a30_36 T_a30).wf = true := by decide +kernel
theorem k3_a30_36 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P7 I_a30_36 T_a30) = true := by decide +kernel
theorem bx_a30_36 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P7.lo:ℝ) ≤ l) (hi : l ≤ (P7.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_36.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_36.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_36 w0_a30_36 w1_a30_36 w2_a30_36 w3_a30_36 k0_a30_36 k1_a30_36 k2_a30_36 k3_a30_36 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_37 : Iv := ⟨(23/32), (3/4), (84109/100000), (90041/100000), (1089/1250), (1321/4000), (28769/100000), (30873/100000), (47/64)⟩
theorem ok_a30_37 : okI P7 I_a30_37 = true := by decide +kernel
theorem w0_a30_37 : (iP1 P7 I_a30_37 T_a30).wf = true := by decide +kernel
theorem k0_a30_37 : check .leaf (iP1 P7 I_a30_37 T_a30) = true := by decide +kernel
theorem w1_a30_37 : (iP2 P7 I_a30_37 T_a30).wf = true := by decide +kernel
theorem k1_a30_37 : check .leaf (iP2 P7 I_a30_37 T_a30) = true := by decide +kernel
theorem w2_a30_37 : (iP3 P7 I_a30_37 T_a30).wf = true := by decide +kernel
theorem k2_a30_37 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P7 I_a30_37 T_a30) = true := by decide +kernel
theorem w3_a30_37 : (iP4 P7 I_a30_37 T_a30).wf = true := by decide +kernel
theorem k3_a30_37 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P7 I_a30_37 T_a30) = true := by decide +kernel
theorem bx_a30_37 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P7.lo:ℝ) ≤ l) (hi : l ≤ (P7.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_37.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_37.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_37 w0_a30_37 w1_a30_37 w2_a30_37 w3_a30_37 k0_a30_37 k1_a30_37 k2_a30_37 k3_a30_37 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_38 : Iv := ⟨(11/16), (23/32), (10621/12500), (1817/2000), (43977/50000), (3747/10000), (1321/4000), (35221/100000), (45/64)⟩
theorem ok_a30_38 : okI P8 I_a30_38 = true := by decide +kernel
theorem w0_a30_38 : (iP1 P8 I_a30_38 T_a30).wf = true := by decide +kernel
theorem k0_a30_38 : check .leaf (iP1 P8 I_a30_38 T_a30) = true := by decide +kernel
theorem w1_a30_38 : (iP2 P8 I_a30_38 T_a30).wf = true := by decide +kernel
theorem k1_a30_38 : check .leaf (iP2 P8 I_a30_38 T_a30) = true := by decide +kernel
theorem w2_a30_38 : (iP3 P8 I_a30_38 T_a30).wf = true := by decide +kernel
theorem k2_a30_38 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf (.cut 2 .leaf (.cut 0 (.cut 0 .leaf .leaf) .leaf))) .leaf)) (iP3 P8 I_a30_38 T_a30) = true := by decide +kernel
theorem w3_a30_38 : (iP4 P8 I_a30_38 T_a30).wf = true := by decide +kernel
theorem k3_a30_38 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf (.cut 0 .leaf .leaf)) .leaf)) (iP4 P8 I_a30_38 T_a30) = true := by decide +kernel
theorem bx_a30_38 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_38.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_38.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_38 w0_a30_38 w1_a30_38 w2_a30_38 w3_a30_38 k0_a30_38 k1_a30_38 k2_a30_38 k3_a30_38 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_39 : Iv := ⟨(23/32), (3/4), (5471/6250), (23353/25000), (90519/100000), (1321/4000), (28769/100000), (30873/100000), (47/64)⟩
theorem ok_a30_39 : okI P8 I_a30_39 = true := by decide +kernel
theorem w0_a30_39 : (iP1 P8 I_a30_39 T_a30).wf = true := by decide +kernel
theorem k0_a30_39 : check .leaf (iP1 P8 I_a30_39 T_a30) = true := by decide +kernel
theorem w1_a30_39 : (iP2 P8 I_a30_39 T_a30).wf = true := by decide +kernel
theorem k1_a30_39 : check .leaf (iP2 P8 I_a30_39 T_a30) = true := by decide +kernel
theorem w2_a30_39 : (iP3 P8 I_a30_39 T_a30).wf = true := by decide +kernel
theorem k2_a30_39 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 0 (.cut 0 .leaf .leaf) .leaf) .leaf))) .leaf)) (iP3 P8 I_a30_39 T_a30) = true := by decide +kernel
theorem w3_a30_39 : (iP4 P8 I_a30_39 T_a30).wf = true := by decide +kernel
theorem k3_a30_39 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf)) (iP4 P8 I_a30_39 T_a30) = true := by decide +kernel
theorem bx_a30_39 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_39.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_39.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_39 w0_a30_39 w1_a30_39 w2_a30_39 w3_a30_39 k0_a30_39 k1_a30_39 k2_a30_39 k3_a30_39 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_40 : Iv := ⟨(5/8), (11/16), (16549/20000), (47213/50000), (44379/50000), (47001/100000), (3747/10000), (42121/100000), (21/32)⟩
theorem ok_a30_40 : okI P3 I_a30_40 = true := by decide +kernel
theorem w0_a30_40 : (iP1 P3 I_a30_40 T_a30).wf = true := by decide +kernel
theorem k0_a30_40 : check .leaf (iP1 P3 I_a30_40 T_a30) = true := by decide +kernel
theorem w1_a30_40 : (iP2 P3 I_a30_40 T_a30).wf = true := by decide +kernel
theorem k1_a30_40 : check .leaf (iP2 P3 I_a30_40 T_a30) = true := by decide +kernel
theorem w2_a30_40 : (iP3 P3 I_a30_40 T_a30).wf = true := by decide +kernel
theorem k2_a30_40 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P3 I_a30_40 T_a30) = true := by decide +kernel
theorem w3_a30_40 : (iP4 P3 I_a30_40 T_a30).wf = true := by decide +kernel
theorem k3_a30_40 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P3 I_a30_40 T_a30) = true := by decide +kernel
theorem bx_a30_40 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_40.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_40.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_40 w0_a30_40 w1_a30_40 w2_a30_40 w3_a30_40 k0_a30_40 k1_a30_40 k2_a30_40 k3_a30_40 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_41 : Iv := ⟨(11/16), (3/4), (88221/100000), (12479/12500), (94197/100000), (3747/10000), (28769/100000), (33023/100000), (23/32)⟩
theorem ok_a30_41 : okI P3 I_a30_41 = true := by decide +kernel
theorem w0_a30_41 : (iP1 P3 I_a30_41 T_a30).wf = true := by decide +kernel
theorem k0_a30_41 : check .leaf (iP1 P3 I_a30_41 T_a30) = true := by decide +kernel
theorem w1_a30_41 : (iP2 P3 I_a30_41 T_a30).wf = true := by decide +kernel
theorem k1_a30_41 : check .leaf (iP2 P3 I_a30_41 T_a30) = true := by decide +kernel
theorem w2_a30_41 : (iP3 P3 I_a30_41 T_a30).wf = true := by decide +kernel
theorem k2_a30_41 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf)) (iP3 P3 I_a30_41 T_a30) = true := by decide +kernel
theorem w3_a30_41 : (iP4 P3 I_a30_41 T_a30).wf = true := by decide +kernel
theorem k3_a30_41 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P3 I_a30_41 T_a30) = true := by decide +kernel
theorem bx_a30_41 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_41.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_41.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_41 w0_a30_41 w1_a30_41 w2_a30_41 w3_a30_41 k0_a30_41 k1_a30_41 k2_a30_41 k3_a30_41 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_42 : Iv := ⟨(5/8), (3/4), (88711/100000), (21173/20000), (97657/100000), (47001/100000), (28769/100000), (37469/100000), (11/16)⟩
theorem ok_a30_42 : okI P4 I_a30_42 = true := by decide +kernel
theorem w0_a30_42 : (iP1 P4 I_a30_42 T_a30).wf = true := by decide +kernel
theorem k0_a30_42 : check .leaf (iP1 P4 I_a30_42 T_a30) = true := by decide +kernel
theorem w1_a30_42 : (iP2 P4 I_a30_42 T_a30).wf = true := by decide +kernel
theorem k1_a30_42 : check .leaf (iP2 P4 I_a30_42 T_a30) = true := by decide +kernel
theorem w2_a30_42 : (iP3 P4 I_a30_42 T_a30).wf = true := by decide +kernel
theorem k2_a30_42 : check .leaf (iP3 P4 I_a30_42 T_a30) = true := by decide +kernel
theorem w3_a30_42 : (iP4 P4 I_a30_42 T_a30).wf = true := by decide +kernel
theorem k3_a30_42 : check .leaf (iP4 P4 I_a30_42 T_a30) = true := by decide +kernel
theorem bx_a30_42 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_42.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_42.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_42 w0_a30_42 w1_a30_42 w2_a30_42 w3_a30_42 k0_a30_42 k1_a30_42 k2_a30_42 k3_a30_42 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_43 : Iv := ⟨(3/4), (13/16), (15837/20000), (18253/20000), (85409/100000), (28769/100000), (4153/20000), (4937/20000), (25/32)⟩
theorem ok_a30_43 : okI P5 I_a30_43 = true := by decide +kernel
theorem w0_a30_43 : (iP1 P5 I_a30_43 T_a30).wf = true := by decide +kernel
theorem k0_a30_43 : check .leaf (iP1 P5 I_a30_43 T_a30) = true := by decide +kernel
theorem w1_a30_43 : (iP2 P5 I_a30_43 T_a30).wf = true := by decide +kernel
theorem k1_a30_43 : check .leaf (iP2 P5 I_a30_43 T_a30) = true := by decide +kernel
theorem w2_a30_43 : (iP3 P5 I_a30_43 T_a30).wf = true := by decide +kernel
theorem k2_a30_43 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P5 I_a30_43 T_a30) = true := by decide +kernel
theorem w3_a30_43 : (iP4 P5 I_a30_43 T_a30).wf = true := by decide +kernel
theorem k3_a30_43 : check (.cut 2 .leaf .leaf) (iP4 P5 I_a30_43 T_a30) = true := by decide +kernel
theorem bx_a30_43 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_43.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_43.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_43 w0_a30_43 w1_a30_43 w2_a30_43 w3_a30_43 k0_a30_43 k1_a30_43 k2_a30_43 k3_a30_43 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_44 : Iv := ⟨(13/16), (7/8), (83643/100000), (95767/100000), (8989/10000), (4153/20000), (6677/50000), (16989/100000), (27/32)⟩
theorem ok_a30_44 : okI P5 I_a30_44 = true := by decide +kernel
theorem w0_a30_44 : (iP1 P5 I_a30_44 T_a30).wf = true := by decide +kernel
theorem k0_a30_44 : check .leaf (iP1 P5 I_a30_44 T_a30) = true := by decide +kernel
theorem w1_a30_44 : (iP2 P5 I_a30_44 T_a30).wf = true := by decide +kernel
theorem k1_a30_44 : check .leaf (iP2 P5 I_a30_44 T_a30) = true := by decide +kernel
theorem w2_a30_44 : (iP3 P5 I_a30_44 T_a30).wf = true := by decide +kernel
theorem k2_a30_44 : check (.cut 2 .leaf .leaf) (iP3 P5 I_a30_44 T_a30) = true := by decide +kernel
theorem w3_a30_44 : (iP4 P5 I_a30_44 T_a30).wf = true := by decide +kernel
theorem k3_a30_44 : check (.cut 2 .leaf .leaf) (iP4 P5 I_a30_44 T_a30) = true := by decide +kernel
theorem bx_a30_44 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_44.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_44.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_44 w0_a30_44 w1_a30_44 w2_a30_44 w3_a30_44 k0_a30_44 k1_a30_44 k2_a30_44 k3_a30_44 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_45 : Iv := ⟨(3/4), (25/32), (10819/12500), (23121/25000), (89563/100000), (28769/100000), (24687/100000), (13353/50000), (49/64)⟩
theorem ok_a30_45 : okI P7 I_a30_45 = true := by decide +kernel
theorem w0_a30_45 : (iP1 P7 I_a30_45 T_a30).wf = true := by decide +kernel
theorem k0_a30_45 : check .leaf (iP1 P7 I_a30_45 T_a30) = true := by decide +kernel
theorem w1_a30_45 : (iP2 P7 I_a30_45 T_a30).wf = true := by decide +kernel
theorem k1_a30_45 : check .leaf (iP2 P7 I_a30_45 T_a30) = true := by decide +kernel
theorem w2_a30_45 : (iP3 P7 I_a30_45 T_a30).wf = true := by decide +kernel
theorem k2_a30_45 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P7 I_a30_45 T_a30) = true := by decide +kernel
theorem w3_a30_45 : (iP4 P7 I_a30_45 T_a30).wf = true := by decide +kernel
theorem k3_a30_45 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P7 I_a30_45 T_a30) = true := by decide +kernel
theorem bx_a30_45 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P7.lo:ℝ) ≤ l) (hi : l ≤ (P7.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_45.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_45.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_45 w0_a30_45 w1_a30_45 w2_a30_45 w3_a30_45 k0_a30_45 k1_a30_45 k2_a30_45 k3_a30_45 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_46 : Iv := ⟨(25/32), (13/16), (11117/12500), (94869/100000), (22987/25000), (24687/100000), (4153/20000), (4541/20000), (51/64)⟩
theorem ok_a30_46 : okI P7 I_a30_46 = true := by decide +kernel
theorem w0_a30_46 : (iP1 P7 I_a30_46 T_a30).wf = true := by decide +kernel
theorem k0_a30_46 : check .leaf (iP1 P7 I_a30_46 T_a30) = true := by decide +kernel
theorem w1_a30_46 : (iP2 P7 I_a30_46 T_a30).wf = true := by decide +kernel
theorem k1_a30_46 : check .leaf (iP2 P7 I_a30_46 T_a30) = true := by decide +kernel
theorem w2_a30_46 : (iP3 P7 I_a30_46 T_a30).wf = true := by decide +kernel
theorem k2_a30_46 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P7 I_a30_46 T_a30) = true := by decide +kernel
theorem w3_a30_46 : (iP4 P7 I_a30_46 T_a30).wf = true := by decide +kernel
theorem k3_a30_46 : check (.cut 2 .leaf .leaf) (iP4 P7 I_a30_46 T_a30) = true := by decide +kernel
theorem bx_a30_46 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P7.lo:ℝ) ≤ l) (hi : l ≤ (P7.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_46.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_46.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_46 w0_a30_46 w1_a30_46 w2_a30_46 w3_a30_46 k0_a30_46 k1_a30_46 k2_a30_46 k3_a30_46 M lo hi Y0 he0 he1 x0 x1 hr hw
end FPL.Disp.Mixed.Window
