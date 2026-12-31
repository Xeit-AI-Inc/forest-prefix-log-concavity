import FPL.Disp.Mixed.Data

/-!
# 5.6(b) (computation) on [1.61, 2.51], part 025

Kernel checks of cells of the certificate of `FPL/Disp/Mixed/Window.lean`: on each cell four polynomials are positive.

S is claimed, not established.
-/

namespace FPL.Disp.Mixed.Window
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
def I_b31_17 : Iv := ⟨(1/8), (9/64), (716/3125), (30229/100000), (26639/100000), (41589/20000), (196167/100000), (201881/100000), (17/128)⟩
theorem ok_b31_17 : okI P2 I_b31_17 = true := by decide +kernel
theorem w0_b31_17 : (iP1 P2 I_b31_17 T_b31).wf = true := by decide +kernel
theorem k0_b31_17 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_b31_17 T_b31) = true := by decide +kernel
theorem w1_b31_17 : (iP2 P2 I_b31_17 T_b31).wf = true := by decide +kernel
theorem k1_b31_17 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P2 I_b31_17 T_b31) = true := by decide +kernel
theorem w2_b31_17 : (iP3 P2 I_b31_17 T_b31).wf = true := by decide +kernel
theorem k2_b31_17 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P2 I_b31_17 T_b31) = true := by decide +kernel
theorem w3_b31_17 : (iP4 P2 I_b31_17 T_b31).wf = true := by decide +kernel
theorem k3_b31_17 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP4 P2 I_b31_17 T_b31) = true := by decide +kernel
theorem bx_b31_17 {l Y x w1 w2 : ℝ} (M : MsgOk T_b31.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b31_17.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b31_17.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b31 l Y x w1 w2 :=
  int_sound ok_b31_17 w0_b31_17 w1_b31_17 w2_b31_17 w3_b31_17 k0_b31_17 k1_b31_17 k2_b31_17 k3_b31_17 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b31_18 : Iv := ⟨(9/64), (5/32), (25439/100000), (33087/100000), (14669/50000), (196167/100000), (18563/10000), (95379/50000), (19/128)⟩
theorem ok_b31_18 : okI P2 I_b31_18 = true := by decide +kernel
theorem w0_b31_18 : (iP1 P2 I_b31_18 T_b31).wf = true := by decide +kernel
theorem k0_b31_18 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_b31_18 T_b31) = true := by decide +kernel
theorem w1_b31_18 : (iP2 P2 I_b31_18 T_b31).wf = true := by decide +kernel
theorem k1_b31_18 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_b31_18 T_b31) = true := by decide +kernel
theorem w2_b31_18 : (iP3 P2 I_b31_18 T_b31).wf = true := by decide +kernel
theorem k2_b31_18 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P2 I_b31_18 T_b31) = true := by decide +kernel
theorem w3_b31_18 : (iP4 P2 I_b31_18 T_b31).wf = true := by decide +kernel
theorem k3_b31_18 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P2 I_b31_18 T_b31) = true := by decide +kernel
theorem bx_b31_18 {l Y x w1 w2 : ℝ} (M : MsgOk T_b31.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b31_18.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b31_18.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b31 l Y x w1 w2 :=
  int_sound ok_b31_18 w0_b31_18 w1_b31_18 w2_b31_18 w3_b31_18 k0_b31_18 k1_b31_18 k2_b31_18 k3_b31_18 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b31_19 : Iv := ⟨(5/32), (3/16), (22439/100000), (1633/5000), (27681/100000), (18563/10000), (83699/50000), (88049/50000), (11/64)⟩
theorem ok_b31_19 : okI P1 I_b31_19 = true := by decide +kernel
theorem w0_b31_19 : (iP1 P1 I_b31_19 T_b31).wf = true := by decide +kernel
theorem k0_b31_19 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P1 I_b31_19 T_b31) = true := by decide +kernel
theorem w1_b31_19 : (iP2 P1 I_b31_19 T_b31).wf = true := by decide +kernel
theorem k1_b31_19 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P1 I_b31_19 T_b31) = true := by decide +kernel
theorem w2_b31_19 : (iP3 P1 I_b31_19 T_b31).wf = true := by decide +kernel
theorem k2_b31_19 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P1 I_b31_19 T_b31) = true := by decide +kernel
theorem w3_b31_19 : (iP4 P1 I_b31_19 T_b31).wf = true := by decide +kernel
theorem k3_b31_19 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P1 I_b31_19 T_b31) = true := by decide +kernel
theorem bx_b31_19 {l Y x w1 w2 : ℝ} (M : MsgOk T_b31.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b31_19.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b31_19.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b31 l Y x w1 w2 :=
  int_sound ok_b31_19 w0_b31_19 w1_b31_19 w2_b31_19 w3_b31_19 k0_b31_19 k1_b31_19 k2_b31_19 k3_b31_19 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b31_20 : Iv := ⟨(5/32), (3/16), (872/3125), (4821/12500), (1669/5000), (18563/10000), (83699/50000), (88049/50000), (11/64)⟩
theorem ok_b31_20 : okI P2 I_b31_20 = true := by decide +kernel
theorem w0_b31_20 : (iP1 P2 I_b31_20 T_b31).wf = true := by decide +kernel
theorem k0_b31_20 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_b31_20 T_b31) = true := by decide +kernel
theorem w1_b31_20 : (iP2 P2 I_b31_20 T_b31).wf = true := by decide +kernel
theorem k1_b31_20 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_b31_20 T_b31) = true := by decide +kernel
theorem w2_b31_20 : (iP3 P2 I_b31_20 T_b31).wf = true := by decide +kernel
theorem k2_b31_20 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P2 I_b31_20 T_b31) = true := by decide +kernel
theorem w3_b31_20 : (iP4 P2 I_b31_20 T_b31).wf = true := by decide +kernel
theorem k3_b31_20 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P2 I_b31_20 T_b31) = true := by decide +kernel
theorem bx_b31_20 {l Y x w1 w2 : ℝ} (M : MsgOk T_b31.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b31_20.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b31_20.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b31 l Y x w1 w2 :=
  int_sound ok_b31_20 w0_b31_20 w1_b31_20 w2_b31_20 w3_b31_20 k0_b31_20 k1_b31_20 k2_b31_20 k3_b31_20 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b31_21 : Iv := ⟨(3/16), (1/4), (1319/5000), (41541/100000), (34249/100000), (83699/50000), (13863/10000), (75991/50000), (7/32)⟩
theorem ok_b31_21 : okI P1 I_b31_21 = true := by decide +kernel
theorem w0_b31_21 : (iP1 P1 I_b31_21 T_b31).wf = true := by decide +kernel
theorem k0_b31_21 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P1 I_b31_21 T_b31) = true := by decide +kernel
theorem w1_b31_21 : (iP2 P1 I_b31_21 T_b31).wf = true := by decide +kernel
theorem k1_b31_21 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P1 I_b31_21 T_b31) = true := by decide +kernel
theorem w2_b31_21 : (iP3 P1 I_b31_21 T_b31).wf = true := by decide +kernel
theorem k2_b31_21 : check (.cut 2 .leaf .leaf) (iP3 P1 I_b31_21 T_b31) = true := by decide +kernel
theorem w3_b31_21 : (iP4 P1 I_b31_21 T_b31).wf = true := by decide +kernel
theorem k3_b31_21 : check (.cut 2 .leaf .leaf) (iP4 P1 I_b31_21 T_b31) = true := by decide +kernel
theorem bx_b31_21 {l Y x w1 w2 : ℝ} (M : MsgOk T_b31.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b31_21.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b31_21.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b31 l Y x w1 w2 :=
  int_sound ok_b31_21 w0_b31_21 w1_b31_21 w2_b31_21 w3_b31_21 k0_b31_21 k1_b31_21 k2_b31_21 k3_b31_21 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b31_22 : Iv := ⟨(3/16), (7/32), (1633/5000), (10941/25000), (38367/100000), (83699/50000), (151983/100000), (159393/100000), (13/64)⟩
theorem ok_b31_22 : okI P2 I_b31_22 = true := by decide +kernel
theorem w0_b31_22 : (iP1 P2 I_b31_22 T_b31).wf = true := by decide +kernel
theorem k0_b31_22 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_b31_22 T_b31) = true := by decide +kernel
theorem w1_b31_22 : (iP2 P2 I_b31_22 T_b31).wf = true := by decide +kernel
theorem k1_b31_22 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_b31_22 T_b31) = true := by decide +kernel
theorem w2_b31_22 : (iP3 P2 I_b31_22 T_b31).wf = true := by decide +kernel
theorem k2_b31_22 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P2 I_b31_22 T_b31) = true := by decide +kernel
theorem w3_b31_22 : (iP4 P2 I_b31_22 T_b31).wf = true := by decide +kernel
theorem k3_b31_22 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P2 I_b31_22 T_b31) = true := by decide +kernel
theorem bx_b31_22 {l Y x w1 w2 : ℝ} (M : MsgOk T_b31.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b31_22.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b31_22.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b31 l Y x w1 w2 :=
  int_sound ok_b31_22 w0_b31_22 w1_b31_22 w2_b31_22 w3_b31_22 k0_b31_22 k1_b31_22 k2_b31_22 k3_b31_22 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b31_23 : Iv := ⟨(7/32), (1/4), (37199/100000), (1522/3125), (21559/50000), (151983/100000), (13863/10000), (145083/100000), (15/64)⟩
theorem ok_b31_23 : okI P2 I_b31_23 = true := by decide +kernel
theorem w0_b31_23 : (iP1 P2 I_b31_23 T_b31).wf = true := by decide +kernel
theorem k0_b31_23 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_b31_23 T_b31) = true := by decide +kernel
theorem w1_b31_23 : (iP2 P2 I_b31_23 T_b31).wf = true := by decide +kernel
theorem k1_b31_23 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_b31_23 T_b31) = true := by decide +kernel
theorem w2_b31_23 : (iP3 P2 I_b31_23 T_b31).wf = true := by decide +kernel
theorem k2_b31_23 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P2 I_b31_23 T_b31) = true := by decide +kernel
theorem w3_b31_23 : (iP4 P2 I_b31_23 T_b31).wf = true := by decide +kernel
theorem k3_b31_23 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P2 I_b31_23 T_b31) = true := by decide +kernel
theorem bx_b31_23 {l Y x w1 w2 : ℝ} (M : MsgOk T_b31.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b31_23.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b31_23.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b31 l Y x w1 w2 :=
  int_sound ok_b31_23 w0_b31_23 w1_b31_23 w2_b31_23 w3_b31_23 k0_b31_23 k1_b31_23 k2_b31_23 k3_b31_23 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b31_24 : Iv := ⟨(1/4), (3/8), (1353/4000), (66333/100000), (10279/20000), (13863/10000), (24521/25000), (58157/50000), (5/16)⟩
theorem ok_b31_24 : okI P0 I_b31_24 = true := by decide +kernel
theorem w0_b31_24 : (iP1 P0 I_b31_24 T_b31).wf = true := by decide +kernel
theorem k0_b31_24 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_b31_24 T_b31) = true := by decide +kernel
theorem w1_b31_24 : (iP2 P0 I_b31_24 T_b31).wf = true := by decide +kernel
theorem k1_b31_24 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 1 (.cut 1 (.cut 1 .leaf .leaf) .leaf) .leaf) (.cut 1 (.cut 1 .leaf .leaf) .leaf))) .leaf) .leaf) (iP2 P0 I_b31_24 T_b31) = true := by decide +kernel
theorem w2_b31_24 : (iP3 P0 I_b31_24 T_b31).wf = true := by decide +kernel
theorem k2_b31_24 : check (.cut 2 .leaf .leaf) (iP3 P0 I_b31_24 T_b31) = true := by decide +kernel
theorem w3_b31_24 : (iP4 P0 I_b31_24 T_b31).wf = true := by decide +kernel
theorem k3_b31_24 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 1 (.cut 1 .leaf .leaf) .leaf) (.cut 1 .leaf .leaf))) .leaf) .leaf) (iP4 P0 I_b31_24 T_b31) = true := by decide +kernel
theorem bx_b31_24 {l Y x w1 w2 : ℝ} (M : MsgOk T_b31.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b31_24.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b31_24.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b31 l Y x w1 w2 :=
  int_sound ok_b31_24 w0_b31_24 w1_b31_24 w2_b31_24 w3_b31_24 k0_b31_24 k1_b31_24 k2_b31_24 k3_b31_24 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b31_25 : Iv := ⟨(3/8), (1/2), (23617/50000), (40657/50000), (1643/2500), (24521/25000), (13863/20000), (82667/100000), (7/16)⟩
theorem ok_b31_25 : okI P0 I_b31_25 = true := by decide +kernel
theorem w0_b31_25 : (iP1 P0 I_b31_25 T_b31).wf = true := by decide +kernel
theorem k0_b31_25 : check (.cut 2 .leaf .leaf) (iP1 P0 I_b31_25 T_b31) = true := by decide +kernel
theorem w1_b31_25 : (iP2 P0 I_b31_25 T_b31).wf = true := by decide +kernel
theorem k1_b31_25 : check (.cut 2 .leaf .leaf) (iP2 P0 I_b31_25 T_b31) = true := by decide +kernel
theorem w2_b31_25 : (iP3 P0 I_b31_25 T_b31).wf = true := by decide +kernel
theorem k2_b31_25 : check .leaf (iP3 P0 I_b31_25 T_b31) = true := by decide +kernel
theorem w3_b31_25 : (iP4 P0 I_b31_25 T_b31).wf = true := by decide +kernel
theorem k3_b31_25 : check (.cut 2 .leaf .leaf) (iP4 P0 I_b31_25 T_b31) = true := by decide +kernel
theorem bx_b31_25 {l Y x w1 w2 : ℝ} (M : MsgOk T_b31.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b31_25.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b31_25.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b31 l Y x w1 w2 :=
  int_sound ok_b31_25 w0_b31_25 w1_b31_25 w2_b31_25 w3_b31_25 k0_b31_25 k1_b31_25 k2_b31_25 k3_b31_25 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b31_26 : Iv := ⟨(1/2), (5/8), (11811/20000), (94341/100000), (9781/12500), (13863/20000), (47001/100000), (1798/3125), (9/16)⟩
theorem ok_b31_26 : okI P0 I_b31_26 = true := by decide +kernel
theorem w0_b31_26 : (iP1 P0 I_b31_26 T_b31).wf = true := by decide +kernel
theorem k0_b31_26 : check .leaf (iP1 P0 I_b31_26 T_b31) = true := by decide +kernel
theorem w1_b31_26 : (iP2 P0 I_b31_26 T_b31).wf = true := by decide +kernel
theorem k1_b31_26 : check .leaf (iP2 P0 I_b31_26 T_b31) = true := by decide +kernel
theorem w2_b31_26 : (iP3 P0 I_b31_26 T_b31).wf = true := by decide +kernel
theorem k2_b31_26 : check .leaf (iP3 P0 I_b31_26 T_b31) = true := by decide +kernel
theorem w3_b31_26 : (iP4 P0 I_b31_26 T_b31).wf = true := by decide +kernel
theorem k3_b31_26 : check .leaf (iP4 P0 I_b31_26 T_b31) = true := by decide +kernel
theorem bx_b31_26 {l Y x w1 w2 : ℝ} (M : MsgOk T_b31.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b31_26.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b31_26.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b31 l Y x w1 w2 :=
  int_sound ok_b31_26 w0_b31_26 w1_b31_26 w2_b31_26 w3_b31_26 k0_b31_26 k1_b31_26 k2_b31_26 k3_b31_26 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b31_27 : Iv := ⟨(5/8), (3/4), (34813/50000), (21173/20000), (4469/5000), (47001/100000), (28769/100000), (37469/100000), (11/16)⟩
theorem ok_b31_27 : okI P0 I_b31_27 = true := by decide +kernel
theorem w0_b31_27 : (iP1 P0 I_b31_27 T_b31).wf = true := by decide +kernel
theorem k0_b31_27 : check .leaf (iP1 P0 I_b31_27 T_b31) = true := by decide +kernel
theorem w1_b31_27 : (iP2 P0 I_b31_27 T_b31).wf = true := by decide +kernel
theorem k1_b31_27 : check .leaf (iP2 P0 I_b31_27 T_b31) = true := by decide +kernel
theorem w2_b31_27 : (iP3 P0 I_b31_27 T_b31).wf = true := by decide +kernel
theorem k2_b31_27 : check .leaf (iP3 P0 I_b31_27 T_b31) = true := by decide +kernel
theorem w3_b31_27 : (iP4 P0 I_b31_27 T_b31).wf = true := by decide +kernel
theorem k3_b31_27 : check .leaf (iP4 P0 I_b31_27 T_b31) = true := by decide +kernel
theorem bx_b31_27 {l Y x w1 w2 : ℝ} (M : MsgOk T_b31.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b31_27.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b31_27.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b31 l Y x w1 w2 :=
  int_sound ok_b31_27 w0_b31_27 w1_b31_27 w2_b31_27 w3_b31_27 k0_b31_27 k1_b31_27 k2_b31_27 k3_b31_27 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b31_28 : Iv := ⟨(3/4), (7/8), (15837/20000), (116197/100000), (19879/20000), (28769/100000), (6677/50000), (20763/100000), (13/16)⟩
theorem ok_b31_28 : okI P0 I_b31_28 = true := by decide +kernel
theorem w0_b31_28 : (iP1 P0 I_b31_28 T_b31).wf = true := by decide +kernel
theorem k0_b31_28 : check .leaf (iP1 P0 I_b31_28 T_b31) = true := by decide +kernel
theorem w1_b31_28 : (iP2 P0 I_b31_28 T_b31).wf = true := by decide +kernel
theorem k1_b31_28 : check .leaf (iP2 P0 I_b31_28 T_b31) = true := by decide +kernel
theorem w2_b31_28 : (iP3 P0 I_b31_28 T_b31).wf = true := by decide +kernel
theorem k2_b31_28 : check .leaf (iP3 P0 I_b31_28 T_b31) = true := by decide +kernel
theorem w3_b31_28 : (iP4 P0 I_b31_28 T_b31).wf = true := by decide +kernel
theorem k3_b31_28 : check .leaf (iP4 P0 I_b31_28 T_b31) = true := by decide +kernel
theorem bx_b31_28 {l Y x w1 w2 : ℝ} (M : MsgOk T_b31.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b31_28.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b31_28.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b31 l Y x w1 w2 :=
  int_sound ok_b31_28 w0_b31_28 w1_b31_28 w2_b31_28 w3_b31_28 k0_b31_28 k1_b31_28 k2_b31_28 k3_b31_28 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b31_29 : Iv := ⟨(7/8), (1), (8791/10000), (125561/100000), (108499/100000), (6677/50000), (0), (0), (1)⟩
theorem ok_b31_29 : okI P0 I_b31_29 = true := by decide +kernel
theorem w0_b31_29 : (iP1 P0 I_b31_29 T_b31).wf = true := by decide +kernel
theorem k0_b31_29 : check .leaf (iP1 P0 I_b31_29 T_b31) = true := by decide +kernel
theorem w1_b31_29 : (iP2 P0 I_b31_29 T_b31).wf = true := by decide +kernel
theorem k1_b31_29 : check .leaf (iP2 P0 I_b31_29 T_b31) = true := by decide +kernel
theorem w2_b31_29 : (iP3 P0 I_b31_29 T_b31).wf = true := by decide +kernel
theorem k2_b31_29 : check .leaf (iP3 P0 I_b31_29 T_b31) = true := by decide +kernel
theorem w3_b31_29 : (iP4 P0 I_b31_29 T_b31).wf = true := by decide +kernel
theorem k3_b31_29 : check .leaf (iP4 P0 I_b31_29 T_b31) = true := by decide +kernel
theorem bx_b31_29 {l Y x w1 w2 : ℝ} (M : MsgOk T_b31.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b31_29.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b31_29.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b31 l Y x w1 w2 :=
  int_sound ok_b31_29 w0_b31_29 w1_b31_29 w2_b31_29 w3_b31_29 k0_b31_29 k1_b31_29 k2_b31_29 k3_b31_29 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c23_0 : Iv := ⟨(0), (1/256), (0), (39/4000), (49/10000), (0), (277259/50000), (554517/100000), (1)⟩
theorem ok_c23_0 : okT P0 I_c23_0 = true := by decide +kernel
theorem w0_c23_0 : (tP1 P0 I_c23_0 T_c23).wf = true := by decide +kernel
theorem k0_c23_0 : check .leaf (tP1 P0 I_c23_0 T_c23) = true := by decide +kernel
theorem w1_c23_0 : (tP2 P0 I_c23_0 T_c23).wf = true := by decide +kernel
theorem k1_c23_0 : check .leaf (tP2 P0 I_c23_0 T_c23) = true := by decide +kernel
theorem w2_c23_0 : (tP3 P0 I_c23_0 T_c23).wf = true := by decide +kernel
theorem k2_c23_0 : check .leaf (tP3 P0 I_c23_0 T_c23) = true := by decide +kernel
theorem w3_c23_0 : (tP4 P0 I_c23_0 T_c23).wf = true := by decide +kernel
theorem k3_c23_0 : check .leaf (tP4 P0 I_c23_0 T_c23) = true := by decide +kernel
theorem bx_c23_0 {l Y x w1 w2 : ℝ} (M : MsgOk T_c23.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he1 : Real.exp (-Y) ≤ (I_c23_0.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c23.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c23 l Y x w1 w2 :=
  tail_sound ok_c23_0 w0_c23_0 w1_c23_0 w2_c23_0 w3_c23_0 k0_c23_0 k1_c23_0 k2_c23_0 k3_c23_0 M lo hi Y0 he1 x0 x1 hr
def I_c23_1 : Iv := ⟨(1/256), (1/128), (313/50000), (1941/100000), (1287/100000), (277259/50000), (121301/25000), (513971/100000), (3/512)⟩
theorem ok_c23_1 : okI P0 I_c23_1 = true := by decide +kernel
theorem w0_c23_1 : (iP1 P0 I_c23_1 T_c23).wf = true := by decide +kernel
theorem k0_c23_1 : check .leaf (iP1 P0 I_c23_1 T_c23) = true := by decide +kernel
theorem w1_c23_1 : (iP2 P0 I_c23_1 T_c23).wf = true := by decide +kernel
theorem k1_c23_1 : check .leaf (iP2 P0 I_c23_1 T_c23) = true := by decide +kernel
theorem w2_c23_1 : (iP3 P0 I_c23_1 T_c23).wf = true := by decide +kernel
theorem k2_c23_1 : check .leaf (iP3 P0 I_c23_1 T_c23) = true := by decide +kernel
theorem w3_c23_1 : (iP4 P0 I_c23_1 T_c23).wf = true := by decide +kernel
theorem k3_c23_1 : check .leaf (iP4 P0 I_c23_1 T_c23) = true := by decide +kernel
theorem bx_c23_1 {l Y x w1 w2 : ℝ} (M : MsgOk T_c23.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c23_1.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c23_1.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c23.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c23 l Y x w1 w2 :=
  int_sound ok_c23_1 w0_c23_1 w1_c23_1 w2_c23_1 w3_c23_1 k0_c23_1 k1_c23_1 k2_c23_1 k3_c23_1 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c23_2 : Iv := ⟨(1/128), (1/64), (1249/100000), (1923/50000), (1279/50000), (121301/25000), (415889/100000), (27791/6250), (3/256)⟩
theorem ok_c23_2 : okI P0 I_c23_2 = true := by decide +kernel
theorem w0_c23_2 : (iP1 P0 I_c23_2 T_c23).wf = true := by decide +kernel
theorem k0_c23_2 : check (.cut 2 .leaf .leaf) (iP1 P0 I_c23_2 T_c23) = true := by decide +kernel
theorem w1_c23_2 : (iP2 P0 I_c23_2 T_c23).wf = true := by decide +kernel
theorem k1_c23_2 : check .leaf (iP2 P0 I_c23_2 T_c23) = true := by decide +kernel
theorem w2_c23_2 : (iP3 P0 I_c23_2 T_c23).wf = true := by decide +kernel
theorem k2_c23_2 : check .leaf (iP3 P0 I_c23_2 T_c23) = true := by decide +kernel
theorem w3_c23_2 : (iP4 P0 I_c23_2 T_c23).wf = true := by decide +kernel
theorem k3_c23_2 : check .leaf (iP4 P0 I_c23_2 T_c23) = true := by decide +kernel
theorem bx_c23_2 {l Y x w1 w2 : ℝ} (M : MsgOk T_c23.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c23_2.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c23_2.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c23.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c23 l Y x w1 w2 :=
  int_sound ok_c23_2 w0_c23_2 w1_c23_2 w2_c23_2 w3_c23_2 k0_c23_2 k1_c23_2 k2_c23_2 k3_c23_2 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c23_3 : Iv := ⟨(1/64), (1/32), (621/25000), (7551/100000), (5051/100000), (415889/100000), (173287/50000), (375341/100000), (3/128)⟩
theorem ok_c23_3 : okI P0 I_c23_3 = true := by decide +kernel
theorem w0_c23_3 : (iP1 P0 I_c23_3 T_c23).wf = true := by decide +kernel
theorem k0_c23_3 : check (.cut 2 .leaf .leaf) (iP1 P0 I_c23_3 T_c23) = true := by decide +kernel
theorem w1_c23_3 : (iP2 P0 I_c23_3 T_c23).wf = true := by decide +kernel
theorem k1_c23_3 : check (.cut 2 .leaf .leaf) (iP2 P0 I_c23_3 T_c23) = true := by decide +kernel
theorem w2_c23_3 : (iP3 P0 I_c23_3 T_c23).wf = true := by decide +kernel
theorem k2_c23_3 : check (.cut 2 .leaf .leaf) (iP3 P0 I_c23_3 T_c23) = true := by decide +kernel
theorem w3_c23_3 : (iP4 P0 I_c23_3 T_c23).wf = true := by decide +kernel
theorem k3_c23_3 : check (.cut 2 .leaf .leaf) (iP4 P0 I_c23_3 T_c23) = true := by decide +kernel
theorem bx_c23_3 {l Y x w1 w2 : ℝ} (M : MsgOk T_c23.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c23_3.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c23_3.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c23.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c23 l Y x w1 w2 :=
  int_sound ok_c23_3 w0_c23_3 w1_c23_3 w2_c23_3 w3_c23_3 k0_c23_3 k1_c23_3 k2_c23_3 k3_c23_3 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c23_4 : Iv := ⟨(1/32), (1/16), (1227/25000), (3643/25000), (4929/50000), (173287/50000), (13863/5000), (153013/50000), (3/64)⟩
theorem ok_c23_4 : okI P0 I_c23_4 = true := by decide +kernel
theorem w0_c23_4 : (iP1 P0 I_c23_4 T_c23).wf = true := by decide +kernel
theorem k0_c23_4 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_c23_4 T_c23) = true := by decide +kernel
theorem w1_c23_4 : (iP2 P0 I_c23_4 T_c23).wf = true := by decide +kernel
theorem k1_c23_4 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P0 I_c23_4 T_c23) = true := by decide +kernel
theorem w2_c23_4 : (iP3 P0 I_c23_4 T_c23).wf = true := by decide +kernel
theorem k2_c23_4 : check (.cut 2 .leaf .leaf) (iP3 P0 I_c23_4 T_c23) = true := by decide +kernel
theorem w3_c23_4 : (iP4 P0 I_c23_4 T_c23).wf = true := by decide +kernel
theorem k3_c23_4 : check (.cut 2 (.cut 1 .leaf .leaf) .leaf) (iP4 P0 I_c23_4 T_c23) = true := by decide +kernel
theorem bx_c23_4 {l Y x w1 w2 : ℝ} (M : MsgOk T_c23.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c23_4.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c23_4.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c23.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c23 l Y x w1 w2 :=
  int_sound ok_c23_4 w0_c23_4 w1_c23_4 w2_c23_4 w3_c23_4 k0_c23_4 k1_c23_4 k2_c23_4 k3_c23_4 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c23_5 : Iv := ⟨(1/16), (5/64), (9587/100000), (3581/20000), (6917/50000), (13863/5000), (50989/20000), (6637/2500), (9/128)⟩
theorem ok_c23_5 : okI P0 I_c23_5 = true := by decide +kernel
theorem w0_c23_5 : (iP1 P0 I_c23_5 T_c23).wf = true := by decide +kernel
theorem k0_c23_5 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_c23_5 T_c23) = true := by decide +kernel
theorem w1_c23_5 : (iP2 P0 I_c23_5 T_c23).wf = true := by decide +kernel
theorem k1_c23_5 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P0 I_c23_5 T_c23) = true := by decide +kernel
theorem w2_c23_5 : (iP3 P0 I_c23_5 T_c23).wf = true := by decide +kernel
theorem k2_c23_5 : check (.cut 2 .leaf .leaf) (iP3 P0 I_c23_5 T_c23) = true := by decide +kernel
theorem w3_c23_5 : (iP4 P0 I_c23_5 T_c23).wf = true := by decide +kernel
theorem k3_c23_5 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P0 I_c23_5 T_c23) = true := by decide +kernel
theorem bx_c23_5 {l Y x w1 w2 : ℝ} (M : MsgOk T_c23.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c23_5.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c23_5.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c23.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c23 l Y x w1 w2 :=
  int_sound ok_c23_5 w0_c23_5 w1_c23_5 w2_c23_5 w3_c23_5 k0_c23_5 k1_c23_5 k2_c23_5 k3_c23_5 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c23_6 : Iv := ⟨(5/64), (3/32), (11847/100000), (5283/25000), (8299/50000), (50989/20000), (236713/100000), (245413/100000), (11/128)⟩
theorem ok_c23_6 : okI P0 I_c23_6 = true := by decide +kernel
theorem w0_c23_6 : (iP1 P0 I_c23_6 T_c23).wf = true := by decide +kernel
theorem k0_c23_6 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_c23_6 T_c23) = true := by decide +kernel
theorem w1_c23_6 : (iP2 P0 I_c23_6 T_c23).wf = true := by decide +kernel
theorem k1_c23_6 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P0 I_c23_6 T_c23) = true := by decide +kernel
theorem w2_c23_6 : (iP3 P0 I_c23_6 T_c23).wf = true := by decide +kernel
theorem k2_c23_6 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P0 I_c23_6 T_c23) = true := by decide +kernel
theorem w3_c23_6 : (iP4 P0 I_c23_6 T_c23).wf = true := by decide +kernel
theorem k3_c23_6 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P0 I_c23_6 T_c23) = true := by decide +kernel
theorem bx_c23_6 {l Y x w1 w2 : ℝ} (M : MsgOk T_c23.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c23_6.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c23_6.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c23.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c23 l Y x w1 w2 :=
  int_sound ok_c23_6 w0_c23_6 w1_c23_6 w2_c23_6 w3_c23_6 k0_c23_6 k1_c23_6 k2_c23_6 k3_c23_6 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c23_7 : Iv := ⟨(3/32), (7/64), (14057/100000), (24257/100000), (2411/12500), (236713/100000), (110649/50000), (228707/100000), (13/128)⟩
theorem ok_c23_7 : okI P0 I_c23_7 = true := by decide +kernel
theorem w0_c23_7 : (iP1 P0 I_c23_7 T_c23).wf = true := by decide +kernel
theorem k0_c23_7 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_c23_7 T_c23) = true := by decide +kernel
theorem w1_c23_7 : (iP2 P0 I_c23_7 T_c23).wf = true := by decide +kernel
theorem k1_c23_7 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P0 I_c23_7 T_c23) = true := by decide +kernel
theorem w2_c23_7 : (iP3 P0 I_c23_7 T_c23).wf = true := by decide +kernel
theorem k2_c23_7 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P0 I_c23_7 T_c23) = true := by decide +kernel
theorem w3_c23_7 : (iP4 P0 I_c23_7 T_c23).wf = true := by decide +kernel
theorem k3_c23_7 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P0 I_c23_7 T_c23) = true := by decide +kernel
theorem bx_c23_7 {l Y x w1 w2 : ℝ} (M : MsgOk T_c23.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c23_7.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c23_7.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c23.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c23 l Y x w1 w2 :=
  int_sound ok_c23_7 w0_c23_7 w1_c23_7 w2_c23_7 w3_c23_7 k0_c23_7 k1_c23_7 k2_c23_7 k3_c23_7 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c23_8 : Iv := ⟨(7/64), (1/8), (16219/100000), (3411/12500), (5477/25000), (110649/50000), (41589/20000), (214397/100000), (15/128)⟩
theorem ok_c23_8 : okI P0 I_c23_8 = true := by decide +kernel
theorem w0_c23_8 : (iP1 P0 I_c23_8 T_c23).wf = true := by decide +kernel
theorem k0_c23_8 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_c23_8 T_c23) = true := by decide +kernel
theorem w1_c23_8 : (iP2 P0 I_c23_8 T_c23).wf = true := by decide +kernel
theorem k1_c23_8 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P0 I_c23_8 T_c23) = true := by decide +kernel
theorem w2_c23_8 : (iP3 P0 I_c23_8 T_c23).wf = true := by decide +kernel
theorem k2_c23_8 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P0 I_c23_8 T_c23) = true := by decide +kernel
theorem w3_c23_8 : (iP4 P0 I_c23_8 T_c23).wf = true := by decide +kernel
theorem k3_c23_8 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P0 I_c23_8 T_c23) = true := by decide +kernel
theorem bx_c23_8 {l Y x w1 w2 : ℝ} (M : MsgOk T_c23.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c23_8.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c23_8.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c23.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c23 l Y x w1 w2 :=
  int_sound ok_c23_8 w0_c23_8 w1_c23_8 w2_c23_8 w3_c23_8 k0_c23_8 k1_c23_8 k2_c23_8 k3_c23_8 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c23_9 : Iv := ⟨(1/8), (5/32), (573/3125), (33087/100000), (812/3125), (41589/20000), (18563/10000), (39233/20000), (9/64)⟩
theorem ok_c23_9 : okI P0 I_c23_9 = true := by decide +kernel
theorem w0_c23_9 : (iP1 P0 I_c23_9 T_c23).wf = true := by decide +kernel
theorem k0_c23_9 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_c23_9 T_c23) = true := by decide +kernel
theorem w1_c23_9 : (iP2 P0 I_c23_9 T_c23).wf = true := by decide +kernel
theorem k1_c23_9 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P0 I_c23_9 T_c23) = true := by decide +kernel
theorem w2_c23_9 : (iP3 P0 I_c23_9 T_c23).wf = true := by decide +kernel
theorem k2_c23_9 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P0 I_c23_9 T_c23) = true := by decide +kernel
theorem w3_c23_9 : (iP4 P0 I_c23_9 T_c23).wf = true := by decide +kernel
theorem k3_c23_9 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P0 I_c23_9 T_c23) = true := by decide +kernel
theorem bx_c23_9 {l Y x w1 w2 : ℝ} (M : MsgOk T_c23.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c23_9.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c23_9.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c23.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c23 l Y x w1 w2 :=
  int_sound ok_c23_9 w0_c23_9 w1_c23_9 w2_c23_9 w3_c23_9 k0_c23_9 k1_c23_9 k2_c23_9 k3_c23_9 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c23_10 : Iv := ⟨(5/32), (3/16), (22439/100000), (4821/12500), (3083/10000), (18563/10000), (83699/50000), (88049/50000), (11/64)⟩
theorem ok_c23_10 : okI P0 I_c23_10 = true := by decide +kernel
theorem w0_c23_10 : (iP1 P0 I_c23_10 T_c23).wf = true := by decide +kernel
theorem k0_c23_10 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_c23_10 T_c23) = true := by decide +kernel
theorem w1_c23_10 : (iP2 P0 I_c23_10 T_c23).wf = true := by decide +kernel
theorem k1_c23_10 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P0 I_c23_10 T_c23) = true := by decide +kernel
theorem w2_c23_10 : (iP3 P0 I_c23_10 T_c23).wf = true := by decide +kernel
theorem k2_c23_10 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P0 I_c23_10 T_c23) = true := by decide +kernel
theorem w3_c23_10 : (iP4 P0 I_c23_10 T_c23).wf = true := by decide +kernel
theorem k3_c23_10 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P0 I_c23_10 T_c23) = true := by decide +kernel
theorem bx_c23_10 {l Y x w1 w2 : ℝ} (M : MsgOk T_c23.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c23_10.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c23_10.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c23.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c23 l Y x w1 w2 :=
  int_sound ok_c23_10 w0_c23_10 w1_c23_10 w2_c23_10 w3_c23_10 k0_c23_10 k1_c23_10 k2_c23_10 k3_c23_10 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c23_11 : Iv := ⟨(3/16), (1/4), (1319/5000), (1522/3125), (7633/20000), (83699/50000), (13863/10000), (75991/50000), (7/32)⟩
theorem ok_c23_11 : okI P0 I_c23_11 = true := by decide +kernel
theorem w0_c23_11 : (iP1 P0 I_c23_11 T_c23).wf = true := by decide +kernel
theorem k0_c23_11 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_c23_11 T_c23) = true := by decide +kernel
theorem w1_c23_11 : (iP2 P0 I_c23_11 T_c23).wf = true := by decide +kernel
theorem k1_c23_11 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP2 P0 I_c23_11 T_c23) = true := by decide +kernel
theorem w2_c23_11 : (iP3 P0 I_c23_11 T_c23).wf = true := by decide +kernel
theorem k2_c23_11 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf .leaf)) (iP3 P0 I_c23_11 T_c23) = true := by decide +kernel
theorem w3_c23_11 : (iP4 P0 I_c23_11 T_c23).wf = true := by decide +kernel
theorem k3_c23_11 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) (.cut 2 .leaf .leaf)) (iP4 P0 I_c23_11 T_c23) = true := by decide +kernel
theorem bx_c23_11 {l Y x w1 w2 : ℝ} (M : MsgOk T_c23.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c23_11.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c23_11.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c23.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c23 l Y x w1 w2 :=
  int_sound ok_c23_11 w0_c23_11 w1_c23_11 w2_c23_11 w3_c23_11 k0_c23_11 k1_c23_11 k2_c23_11 k3_c23_11 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c23_12 : Iv := ⟨(1/4), (5/16), (1353/4000), (49697/100000), (42077/100000), (13863/10000), (29079/25000), (2537/2000), (9/32)⟩
theorem ok_c23_12 : okI P1 I_c23_12 = true := by decide +kernel
theorem w0_c23_12 : (iP1 P1 I_c23_12 T_c23).wf = true := by decide +kernel
theorem k0_c23_12 : check (.cut 2 .leaf .leaf) (iP1 P1 I_c23_12 T_c23) = true := by decide +kernel
theorem w1_c23_12 : (iP2 P1 I_c23_12 T_c23).wf = true := by decide +kernel
theorem k1_c23_12 : check (.cut 2 .leaf .leaf) (iP2 P1 I_c23_12 T_c23) = true := by decide +kernel
theorem w2_c23_12 : (iP3 P1 I_c23_12 T_c23).wf = true := by decide +kernel
theorem k2_c23_12 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P1 I_c23_12 T_c23) = true := by decide +kernel
theorem w3_c23_12 : (iP4 P1 I_c23_12 T_c23).wf = true := by decide +kernel
theorem k3_c23_12 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P1 I_c23_12 T_c23) = true := by decide +kernel
theorem bx_c23_12 {l Y x w1 w2 : ℝ} (M : MsgOk T_c23.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c23_12.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c23_12.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c23.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c23 l Y x w1 w2 :=
  int_sound ok_c23_12 w0_c23_12 w1_c23_12 w2_c23_12 w3_c23_12 k0_c23_12 k1_c23_12 k2_c23_12 k3_c23_12 M lo hi Y0 he0 he1 x0 x1 hr hw
end FPL.Disp.Mixed.Window
