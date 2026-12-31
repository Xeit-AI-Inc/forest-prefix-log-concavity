import FPL.Disp.Mixed.Data

/-!
# 5.6(b) (computation) on [1.61, 2.51], part 009

Kernel checks of cells of the certificate of `FPL/Disp/Mixed/Window.lean`: on each cell four polynomials are positive.

S is claimed, not established.
-/

namespace FPL.Disp.Mixed.Window
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
def I_c1b_16 : Iv := ⟨(17/128), (9/64), (26503/100000), (30229/100000), (5677/20000), (100941/50000), (196167/100000), (99491/50000), (35/256)⟩
theorem ok_c1b_16 : okI P4 I_c1b_16 = true := by decide +kernel
theorem w0_c1b_16 : (iP1 P4 I_c1b_16 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_16 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_c1b_16 T_c1b) = true := by decide +kernel
theorem w1_c1b_16 : (iP2 P4 I_c1b_16 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_16 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P4 I_c1b_16 T_c1b) = true := by decide +kernel
theorem w2_c1b_16 : (iP3 P4 I_c1b_16 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_16 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P4 I_c1b_16 T_c1b) = true := by decide +kernel
theorem w3_c1b_16 : (iP4 P4 I_c1b_16 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_16 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf))) (iP4 P4 I_c1b_16 T_c1b) = true := by decide +kernel
theorem bx_c1b_16 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_16.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_16.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_16 w0_c1b_16 w1_c1b_16 w2_c1b_16 w3_c1b_16 k0_c1b_16 k1_c1b_16 k2_c1b_16 k3_c1b_16 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_17 : Iv := ⟨(9/64), (5/32), (25439/100000), (30529/100000), (14009/50000), (196167/100000), (18563/10000), (95379/50000), (19/128)⟩
theorem ok_c1b_17 : okI P3 I_c1b_17 = true := by decide +kernel
theorem w0_c1b_17 : (iP1 P3 I_c1b_17 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_17 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P3 I_c1b_17 T_c1b) = true := by decide +kernel
theorem w1_c1b_17 : (iP2 P3 I_c1b_17 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_17 : check (.cut 2 .leaf .leaf) (iP2 P3 I_c1b_17 T_c1b) = true := by decide +kernel
theorem w2_c1b_17 : (iP3 P3 I_c1b_17 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_17 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP3 P3 I_c1b_17 T_c1b) = true := by decide +kernel
theorem w3_c1b_17 : (iP4 P3 I_c1b_17 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_17 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP4 P3 I_c1b_17 T_c1b) = true := by decide +kernel
theorem bx_c1b_17 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_17.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_17.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_17 w0_c1b_17 w1_c1b_17 w2_c1b_17 w3_c1b_17 k0_c1b_17 k1_c1b_17 k2_c1b_17 k3_c1b_17 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_18 : Iv := ⟨(9/64), (5/32), (27863/100000), (33087/100000), (3051/10000), (196167/100000), (18563/10000), (95379/50000), (19/128)⟩
theorem ok_c1b_18 : okI P4 I_c1b_18 = true := by decide +kernel
theorem w0_c1b_18 : (iP1 P4 I_c1b_18 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_18 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_c1b_18 T_c1b) = true := by decide +kernel
theorem w1_c1b_18 : (iP2 P4 I_c1b_18 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_18 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P4 I_c1b_18 T_c1b) = true := by decide +kernel
theorem w2_c1b_18 : (iP3 P4 I_c1b_18 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_18 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P4 I_c1b_18 T_c1b) = true := by decide +kernel
theorem w3_c1b_18 : (iP4 P4 I_c1b_18 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_18 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 1 .leaf .leaf) .leaf)) .leaf))) (iP4 P4 I_c1b_18 T_c1b) = true := by decide +kernel
theorem bx_c1b_18 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_18.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_18.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_18 w0_c1b_18 w1_c1b_18 w2_c1b_18 w3_c1b_18 k0_c1b_18 k1_c1b_18 k2_c1b_18 k3_c1b_18 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_19 : Iv := ⟨(5/32), (11/64), (22439/100000), (3031/10000), (26453/100000), (18563/10000), (176099/100000), (723/400), (21/128)⟩
theorem ok_c1b_19 : okI P1 I_c1b_19 = true := by decide +kernel
theorem w0_c1b_19 : (iP1 P1 I_c1b_19 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_19 : check (.cut 2 .leaf .leaf) (iP1 P1 I_c1b_19 T_c1b) = true := by decide +kernel
theorem w1_c1b_19 : (iP2 P1 I_c1b_19 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_19 : check (.cut 2 .leaf .leaf) (iP2 P1 I_c1b_19 T_c1b) = true := by decide +kernel
theorem w2_c1b_19 : (iP3 P1 I_c1b_19 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_19 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf (.cut 1 .leaf .leaf)))) (iP3 P1 I_c1b_19 T_c1b) = true := by decide +kernel
theorem w3_c1b_19 : (iP4 P1 I_c1b_19 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_19 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf)))) (iP4 P1 I_c1b_19 T_c1b) = true := by decide +kernel
theorem bx_c1b_19 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_19.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_19.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_19 w0_c1b_19 w1_c1b_19 w2_c1b_19 w3_c1b_19 k0_c1b_19 k1_c1b_19 k2_c1b_19 k3_c1b_19 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_20 : Iv := ⟨(11/64), (3/16), (24429/100000), (29569/100000), (27033/100000), (176099/100000), (83699/50000), (171653/100000), (23/128)⟩
theorem ok_c1b_20 : okI P5 I_c1b_20 = true := by decide +kernel
theorem w0_c1b_20 : (iP1 P5 I_c1b_20 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_20 : check (.cut 2 .leaf .leaf) (iP1 P5 I_c1b_20 T_c1b) = true := by decide +kernel
theorem w1_c1b_20 : (iP2 P5 I_c1b_20 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_20 : check (.cut 2 .leaf .leaf) (iP2 P5 I_c1b_20 T_c1b) = true := by decide +kernel
theorem w2_c1b_20 : (iP3 P5 I_c1b_20 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_20 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP3 P5 I_c1b_20 T_c1b) = true := by decide +kernel
theorem w3_c1b_20 : (iP4 P5 I_c1b_20 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_20 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf)))) (iP4 P5 I_c1b_20 T_c1b) = true := by decide +kernel
theorem bx_c1b_20 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_20.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_20.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_20 w0_c1b_20 w1_c1b_20 w2_c1b_20 w3_c1b_20 k0_c1b_20 k1_c1b_20 k2_c1b_20 k3_c1b_20 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_21 : Iv := ⟨(11/64), (3/16), (27413/100000), (1633/5000), (3759/12500), (176099/100000), (83699/50000), (171653/100000), (23/128)⟩
theorem ok_c1b_21 : okI P6 I_c1b_21 = true := by decide +kernel
theorem w0_c1b_21 : (iP1 P6 I_c1b_21 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_21 : check (.cut 2 .leaf .leaf) (iP1 P6 I_c1b_21 T_c1b) = true := by decide +kernel
theorem w1_c1b_21 : (iP2 P6 I_c1b_21 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_21 : check (.cut 2 .leaf .leaf) (iP2 P6 I_c1b_21 T_c1b) = true := by decide +kernel
theorem w2_c1b_21 : (iP3 P6 I_c1b_21 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_21 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP3 P6 I_c1b_21 T_c1b) = true := by decide +kernel
theorem w3_c1b_21 : (iP4 P6 I_c1b_21 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_21 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP4 P6 I_c1b_21 T_c1b) = true := by decide +kernel
theorem bx_c1b_21 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_21.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_21.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_21 w0_c1b_21 w1_c1b_21 w2_c1b_21 w3_c1b_21 k0_c1b_21 k1_c1b_21 k2_c1b_21 k3_c1b_21 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_22 : Iv := ⟨(5/32), (11/64), (872/3125), (7173/20000), (6393/20000), (18563/10000), (176099/100000), (723/400), (21/128)⟩
theorem ok_c1b_22 : okI P2 I_c1b_22 = true := by decide +kernel
theorem w0_c1b_22 : (iP1 P2 I_c1b_22 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_22 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_c1b_22 T_c1b) = true := by decide +kernel
theorem w1_c1b_22 : (iP2 P2 I_c1b_22 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_22 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_c1b_22 T_c1b) = true := by decide +kernel
theorem w2_c1b_22 : (iP3 P2 I_c1b_22 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_22 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P2 I_c1b_22 T_c1b) = true := by decide +kernel
theorem w3_c1b_22 : (iP4 P2 I_c1b_22 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_22 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P2 I_c1b_22 T_c1b) = true := by decide +kernel
theorem bx_c1b_22 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_22.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_22.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_22 w0_c1b_22 w1_c1b_22 w2_c1b_22 w3_c1b_22 k0_c1b_22 k1_c1b_22 k2_c1b_22 k3_c1b_22 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_23 : Iv := ⟨(11/64), (3/16), (3031/10000), (4821/12500), (17263/50000), (176099/100000), (83699/50000), (171653/100000), (23/128)⟩
theorem ok_c1b_23 : okI P2 I_c1b_23 = true := by decide +kernel
theorem w0_c1b_23 : (iP1 P2 I_c1b_23 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_23 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_c1b_23 T_c1b) = true := by decide +kernel
theorem w1_c1b_23 : (iP2 P2 I_c1b_23 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_23 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_c1b_23 T_c1b) = true := by decide +kernel
theorem w2_c1b_23 : (iP3 P2 I_c1b_23 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_23 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P2 I_c1b_23 T_c1b) = true := by decide +kernel
theorem w3_c1b_23 : (iP4 P2 I_c1b_23 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_23 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P2 I_c1b_23 T_c1b) = true := by decide +kernel
theorem bx_c1b_23 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_23.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_23.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_23 w0_c1b_23 w1_c1b_23 w2_c1b_23 w3_c1b_23 k0_c1b_23 k1_c1b_23 k2_c1b_23 k3_c1b_23 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_24 : Iv := ⟨(3/16), (13/64), (1319/5000), (6991/20000), (30761/100000), (83699/50000), (79697/50000), (32663/20000), (25/128)⟩
theorem ok_c1b_24 : okI P1 I_c1b_24 = true := by decide +kernel
theorem w0_c1b_24 : (iP1 P1 I_c1b_24 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_24 : check (.cut 2 .leaf .leaf) (iP1 P1 I_c1b_24 T_c1b) = true := by decide +kernel
theorem w1_c1b_24 : (iP2 P1 I_c1b_24 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_24 : check (.cut 2 .leaf .leaf) (iP2 P1 I_c1b_24 T_c1b) = true := by decide +kernel
theorem w2_c1b_24 : (iP3 P1 I_c1b_24 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_24 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P1 I_c1b_24 T_c1b) = true := by decide +kernel
theorem w3_c1b_24 : (iP4 P1 I_c1b_24 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_24 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf .leaf)))) (iP4 P1 I_c1b_24 T_c1b) = true := by decide +kernel
theorem bx_c1b_24 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_24.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_24.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_24 w0_c1b_24 w1_c1b_24 w2_c1b_24 w3_c1b_24 k0_c1b_24 k1_c1b_24 k2_c1b_24 k3_c1b_24 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_25 : Iv := ⟨(13/64), (7/32), (14147/50000), (37199/100000), (32847/100000), (79697/50000), (151983/100000), (155619/100000), (27/128)⟩
theorem ok_c1b_25 : okI P1 I_c1b_25 = true := by decide +kernel
theorem w0_c1b_25 : (iP1 P1 I_c1b_25 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_25 : check (.cut 2 .leaf .leaf) (iP1 P1 I_c1b_25 T_c1b) = true := by decide +kernel
theorem w1_c1b_25 : (iP2 P1 I_c1b_25 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_25 : check (.cut 2 .leaf .leaf) (iP2 P1 I_c1b_25 T_c1b) = true := by decide +kernel
theorem w2_c1b_25 : (iP3 P1 I_c1b_25 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_25 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P1 I_c1b_25 T_c1b) = true := by decide +kernel
theorem w3_c1b_25 : (iP4 P1 I_c1b_25 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_25 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P1 I_c1b_25 T_c1b) = true := by decide +kernel
theorem bx_c1b_25 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_25.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_25.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_25 w0_c1b_25 w1_c1b_25 w2_c1b_25 w3_c1b_25 k0_c1b_25 k1_c1b_25 k2_c1b_25 k3_c1b_25 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_26 : Iv := ⟨(7/32), (1/4), (7543/25000), (37757/100000), (17019/50000), (151983/100000), (13863/10000), (145083/100000), (15/64)⟩
theorem ok_c1b_26 : okI P5 I_c1b_26 = true := by decide +kernel
theorem w0_c1b_26 : (iP1 P5 I_c1b_26 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_26 : check (.cut 2 .leaf .leaf) (iP1 P5 I_c1b_26 T_c1b) = true := by decide +kernel
theorem w1_c1b_26 : (iP2 P5 I_c1b_26 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_26 : check (.cut 2 .leaf .leaf) (iP2 P5 I_c1b_26 T_c1b) = true := by decide +kernel
theorem w2_c1b_26 : (iP3 P5 I_c1b_26 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_26 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P5 I_c1b_26 T_c1b) = true := by decide +kernel
theorem w3_c1b_26 : (iP4 P5 I_c1b_26 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_26 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P5 I_c1b_26 T_c1b) = true := by decide +kernel
theorem bx_c1b_26 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_26.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_26.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_26 w0_c1b_26 w1_c1b_26 w2_c1b_26 w3_c1b_26 k0_c1b_26 k1_c1b_26 k2_c1b_26 k3_c1b_26 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_27 : Iv := ⟨(7/32), (1/4), (33747/100000), (41541/100000), (37721/100000), (151983/100000), (13863/10000), (145083/100000), (15/64)⟩
theorem ok_c1b_27 : okI P6 I_c1b_27 = true := by decide +kernel
theorem w0_c1b_27 : (iP1 P6 I_c1b_27 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_27 : check (.cut 2 .leaf .leaf) (iP1 P6 I_c1b_27 T_c1b) = true := by decide +kernel
theorem w1_c1b_27 : (iP2 P6 I_c1b_27 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_27 : check (.cut 2 .leaf .leaf) (iP2 P6 I_c1b_27 T_c1b) = true := by decide +kernel
theorem w2_c1b_27 : (iP3 P6 I_c1b_27 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_27 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P6 I_c1b_27 T_c1b) = true := by decide +kernel
theorem w3_c1b_27 : (iP4 P6 I_c1b_27 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_27 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P6 I_c1b_27 T_c1b) = true := by decide +kernel
theorem bx_c1b_27 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_27.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_27.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_27 w0_c1b_27 w1_c1b_27 w2_c1b_27 w3_c1b_27 k0_c1b_27 k1_c1b_27 k2_c1b_27 k3_c1b_27 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_28 : Iv := ⟨(3/16), (13/64), (1633/5000), (103/250), (18511/50000), (83699/50000), (79697/50000), (32663/20000), (25/128)⟩
theorem ok_c1b_28 : okI P2 I_c1b_28 = true := by decide +kernel
theorem w0_c1b_28 : (iP1 P2 I_c1b_28 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_28 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_c1b_28 T_c1b) = true := by decide +kernel
theorem w1_c1b_28 : (iP2 P2 I_c1b_28 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_28 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_c1b_28 T_c1b) = true := by decide +kernel
theorem w2_c1b_28 : (iP3 P2 I_c1b_28 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_28 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P2 I_c1b_28 T_c1b) = true := by decide +kernel
theorem w3_c1b_28 : (iP4 P2 I_c1b_28 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_28 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 0 .leaf .leaf) .leaf)) .leaf))) (iP4 P2 I_c1b_28 T_c1b) = true := by decide +kernel
theorem bx_c1b_28 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_28.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_28.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_28 w0_c1b_28 w1_c1b_28 w2_c1b_28 w3_c1b_28 k0_c1b_28 k1_c1b_28 k2_c1b_28 k3_c1b_28 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_29 : Iv := ⟨(13/64), (7/32), (6991/20000), (8107/20000), (7557/20000), (79697/50000), (151983/100000), (155619/100000), (27/128)⟩
theorem ok_c1b_29 : okI P3 I_c1b_29 = true := by decide +kernel
theorem w0_c1b_29 : (iP1 P3 I_c1b_29 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_29 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P3 I_c1b_29 T_c1b) = true := by decide +kernel
theorem w1_c1b_29 : (iP2 P3 I_c1b_29 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_29 : check (.cut 2 .leaf .leaf) (iP2 P3 I_c1b_29 T_c1b) = true := by decide +kernel
theorem w2_c1b_29 : (iP3 P3 I_c1b_29 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_29 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P3 I_c1b_29 T_c1b) = true := by decide +kernel
theorem w3_c1b_29 : (iP4 P3 I_c1b_29 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_29 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf))) (iP4 P3 I_c1b_29 T_c1b) = true := by decide +kernel
theorem bx_c1b_29 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_29.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_29.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_29 w0_c1b_29 w1_c1b_29 w2_c1b_29 w3_c1b_29 k0_c1b_29 k1_c1b_29 k2_c1b_29 k3_c1b_29 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_30 : Iv := ⟨(13/64), (7/32), (19063/50000), (10941/25000), (20493/50000), (79697/50000), (151983/100000), (155619/100000), (27/128)⟩
theorem ok_c1b_30 : okI P4 I_c1b_30 = true := by decide +kernel
theorem w0_c1b_30 : (iP1 P4 I_c1b_30 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_30 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_c1b_30 T_c1b) = true := by decide +kernel
theorem w1_c1b_30 : (iP2 P4 I_c1b_30 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_30 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P4 I_c1b_30 T_c1b) = true := by decide +kernel
theorem w2_c1b_30 : (iP3 P4 I_c1b_30 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_30 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P4 I_c1b_30 T_c1b) = true := by decide +kernel
theorem w3_c1b_30 : (iP4 P4 I_c1b_30 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_30 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf))) (iP4 P4 I_c1b_30 T_c1b) = true := by decide +kernel
theorem bx_c1b_30 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_30.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_30.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_30 w0_c1b_30 w1_c1b_30 w2_c1b_30 w3_c1b_30 k0_c1b_30 k1_c1b_30 k2_c1b_30 k3_c1b_30 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_31 : Iv := ⟨(7/32), (15/64), (37199/100000), (5361/12500), (8017/20000), (151983/100000), (36271/25000), (148473/100000), (29/128)⟩
theorem ok_c1b_31 : okI P3 I_c1b_31 = true := by decide +kernel
theorem w0_c1b_31 : (iP1 P3 I_c1b_31 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_31 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P3 I_c1b_31 T_c1b) = true := by decide +kernel
theorem w1_c1b_31 : (iP2 P3 I_c1b_31 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_31 : check (.cut 2 .leaf .leaf) (iP2 P3 I_c1b_31 T_c1b) = true := by decide +kernel
theorem w2_c1b_31 : (iP3 P3 I_c1b_31 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_31 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P3 I_c1b_31 T_c1b) = true := by decide +kernel
theorem w3_c1b_31 : (iP4 P3 I_c1b_31 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_31 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf))) (iP4 P3 I_c1b_31 T_c1b) = true := by decide +kernel
theorem bx_c1b_31 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_31.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_31.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_31 w0_c1b_31 w1_c1b_31 w2_c1b_31 w3_c1b_31 k0_c1b_31 k1_c1b_31 k2_c1b_31 k3_c1b_31 M lo hi Y0 he0 he1 x0 x1 hr hw
end FPL.Disp.Mixed.Window
