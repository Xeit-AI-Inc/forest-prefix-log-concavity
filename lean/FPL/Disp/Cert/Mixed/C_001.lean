import FPL.Disp.Mixed.Data

/-!
# 5.6(b) (computation) on [1.61, 2.51], part 001

Kernel checks of cells of the certificate of `FPL/Disp/Mixed/Window.lean`: on each cell four polynomials are positive.

S is claimed, not established.
-/

namespace FPL.Disp.Mixed.Window
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
def I_c1a_21 : Iv := ⟨(7/64), (1/8), (16219/100000), (716/3125), (19623/100000), (110649/50000), (41589/20000), (214397/100000), (15/128)⟩
theorem ok_c1a_21 : okI P1 I_c1a_21 = true := by decide +kernel
theorem w0_c1a_21 : (iP1 P1 I_c1a_21 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_21 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P1 I_c1a_21 T_c1a) = true := by decide +kernel
theorem w1_c1a_21 : (iP2 P1 I_c1a_21 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_21 : check (.cut 2 .leaf .leaf) (iP2 P1 I_c1a_21 T_c1a) = true := by decide +kernel
theorem w2_c1a_21 : (iP3 P1 I_c1a_21 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_21 : check (.cut 2 .leaf .leaf) (iP3 P1 I_c1a_21 T_c1a) = true := by decide +kernel
theorem w3_c1a_21 : (iP4 P1 I_c1a_21 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_21 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P1 I_c1a_21 T_c1a) = true := by decide +kernel
theorem bx_c1a_21 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_21.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_21.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_21 w0_c1a_21 w1_c1a_21 w2_c1a_21 w3_c1a_21 k0_c1a_21 k1_c1a_21 k2_c1a_21 k3_c1a_21 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_22 : Iv := ⟨(7/64), (1/8), (20319/100000), (3411/12500), (4773/20000), (110649/50000), (41589/20000), (214397/100000), (15/128)⟩
theorem ok_c1a_22 : okI P2 I_c1a_22 = true := by decide +kernel
theorem w0_c1a_22 : (iP1 P2 I_c1a_22 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_22 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP1 P2 I_c1a_22 T_c1a) = true := by decide +kernel
theorem w1_c1a_22 : (iP2 P2 I_c1a_22 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_22 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P2 I_c1a_22 T_c1a) = true := by decide +kernel
theorem w2_c1a_22 : (iP3 P2 I_c1a_22 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_22 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) (.cut 2 .leaf .leaf)) (iP3 P2 I_c1a_22 T_c1a) = true := by decide +kernel
theorem w3_c1a_22 : (iP4 P2 I_c1a_22 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_22 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (.cut 2 .leaf .leaf)) (iP4 P2 I_c1a_22 T_c1a) = true := by decide +kernel
theorem bx_c1a_22 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_22.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_22.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_22 w0_c1a_22 w1_c1a_22 w2_c1a_22 w3_c1a_22 k0_c1a_22 k1_c1a_22 k2_c1a_22 k3_c1a_22 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_23 : Iv := ⟨(1/8), (9/64), (573/3125), (25439/100000), (686/3125), (41589/20000), (196167/100000), (201881/100000), (17/128)⟩
theorem ok_c1a_23 : okI P1 I_c1a_23 = true := by decide +kernel
theorem w0_c1a_23 : (iP1 P1 I_c1a_23 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_23 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P1 I_c1a_23 T_c1a) = true := by decide +kernel
theorem w1_c1a_23 : (iP2 P1 I_c1a_23 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_23 : check (.cut 2 .leaf .leaf) (iP2 P1 I_c1a_23 T_c1a) = true := by decide +kernel
theorem w2_c1a_23 : (iP3 P1 I_c1a_23 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_23 : check (.cut 2 .leaf .leaf) (iP3 P1 I_c1a_23 T_c1a) = true := by decide +kernel
theorem w3_c1a_23 : (iP4 P1 I_c1a_23 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_23 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP4 P1 I_c1a_23 T_c1a) = true := by decide +kernel
theorem bx_c1a_23 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_23.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_23.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_23 w0_c1a_23 w1_c1a_23 w2_c1a_23 w3_c1a_23 k0_c1a_23 k1_c1a_23 k2_c1a_23 k3_c1a_23 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_24 : Iv := ⟨(9/64), (5/32), (2551/12500), (872/3125), (6057/25000), (196167/100000), (18563/10000), (95379/50000), (19/128)⟩
theorem ok_c1a_24 : okI P1 I_c1a_24 = true := by decide +kernel
theorem w0_c1a_24 : (iP1 P1 I_c1a_24 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_24 : check (.cut 2 .leaf .leaf) (iP1 P1 I_c1a_24 T_c1a) = true := by decide +kernel
theorem w1_c1a_24 : (iP2 P1 I_c1a_24 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_24 : check (.cut 2 .leaf .leaf) (iP2 P1 I_c1a_24 T_c1a) = true := by decide +kernel
theorem w2_c1a_24 : (iP3 P1 I_c1a_24 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_24 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P1 I_c1a_24 T_c1a) = true := by decide +kernel
theorem w3_c1a_24 : (iP4 P1 I_c1a_24 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_24 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P1 I_c1a_24 T_c1a) = true := by decide +kernel
theorem bx_c1a_24 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_24.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_24.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_24 w0_c1a_24 w1_c1a_24 w2_c1a_24 w3_c1a_24 k0_c1a_24 k1_c1a_24 k2_c1a_24 k3_c1a_24 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_25 : Iv := ⟨(1/8), (9/64), (716/3125), (30229/100000), (26639/100000), (41589/20000), (196167/100000), (201881/100000), (17/128)⟩
theorem ok_c1a_25 : okI P2 I_c1a_25 = true := by decide +kernel
theorem w0_c1a_25 : (iP1 P2 I_c1a_25 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_25 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_c1a_25 T_c1a) = true := by decide +kernel
theorem w1_c1a_25 : (iP2 P2 I_c1a_25 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_25 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_c1a_25 T_c1a) = true := by decide +kernel
theorem w2_c1a_25 : (iP3 P2 I_c1a_25 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_25 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) (.cut 2 .leaf .leaf)) (iP3 P2 I_c1a_25 T_c1a) = true := by decide +kernel
theorem w3_c1a_25 : (iP4 P2 I_c1a_25 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_25 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) (.cut 2 .leaf .leaf)) (iP4 P2 I_c1a_25 T_c1a) = true := by decide +kernel
theorem bx_c1a_25 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_25.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_25.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_25 w0_c1a_25 w1_c1a_25 w2_c1a_25 w3_c1a_25 k0_c1a_25 k1_c1a_25 k2_c1a_25 k3_c1a_25 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_26 : Iv := ⟨(9/64), (5/32), (25439/100000), (30529/100000), (14009/50000), (196167/100000), (18563/10000), (95379/50000), (19/128)⟩
theorem ok_c1a_26 : okI P3 I_c1a_26 = true := by decide +kernel
theorem w0_c1a_26 : (iP1 P3 I_c1a_26 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_26 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P3 I_c1a_26 T_c1a) = true := by decide +kernel
theorem w1_c1a_26 : (iP2 P3 I_c1a_26 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_26 : check (.cut 2 .leaf .leaf) (iP2 P3 I_c1a_26 T_c1a) = true := by decide +kernel
theorem w2_c1a_26 : (iP3 P3 I_c1a_26 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_26 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P3 I_c1a_26 T_c1a) = true := by decide +kernel
theorem w3_c1a_26 : (iP4 P3 I_c1a_26 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_26 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P3 I_c1a_26 T_c1a) = true := by decide +kernel
theorem bx_c1a_26 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_26.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_26.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_26 w0_c1a_26 w1_c1a_26 w2_c1a_26 w3_c1a_26 k0_c1a_26 k1_c1a_26 k2_c1a_26 k3_c1a_26 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_27 : Iv := ⟨(9/64), (5/32), (27863/100000), (33087/100000), (3051/10000), (196167/100000), (18563/10000), (95379/50000), (19/128)⟩
theorem ok_c1a_27 : okI P4 I_c1a_27 = true := by decide +kernel
theorem w0_c1a_27 : (iP1 P4 I_c1a_27 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_27 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_c1a_27 T_c1a) = true := by decide +kernel
theorem w1_c1a_27 : (iP2 P4 I_c1a_27 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_27 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P4 I_c1a_27 T_c1a) = true := by decide +kernel
theorem w2_c1a_27 : (iP3 P4 I_c1a_27 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_27 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) (.cut 2 .leaf .leaf)) (iP3 P4 I_c1a_27 T_c1a) = true := by decide +kernel
theorem w3_c1a_27 : (iP4 P4 I_c1a_27 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_27 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) (.cut 2 .leaf .leaf)) (iP4 P4 I_c1a_27 T_c1a) = true := by decide +kernel
theorem bx_c1a_27 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_27.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_27.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_27 w0_c1a_27 w1_c1a_27 w2_c1a_27 w3_c1a_27 k0_c1a_27 k1_c1a_27 k2_c1a_27 k3_c1a_27 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_28 : Iv := ⟨(5/32), (11/64), (22439/100000), (3031/10000), (26453/100000), (18563/10000), (176099/100000), (723/400), (21/128)⟩
theorem ok_c1a_28 : okI P1 I_c1a_28 = true := by decide +kernel
theorem w0_c1a_28 : (iP1 P1 I_c1a_28 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_28 : check (.cut 2 .leaf .leaf) (iP1 P1 I_c1a_28 T_c1a) = true := by decide +kernel
theorem w1_c1a_28 : (iP2 P1 I_c1a_28 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_28 : check (.cut 2 .leaf .leaf) (iP2 P1 I_c1a_28 T_c1a) = true := by decide +kernel
theorem w2_c1a_28 : (iP3 P1 I_c1a_28 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_28 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf .leaf)) (iP3 P1 I_c1a_28 T_c1a) = true := by decide +kernel
theorem w3_c1a_28 : (iP4 P1 I_c1a_28 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_28 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf .leaf)) (iP4 P1 I_c1a_28 T_c1a) = true := by decide +kernel
theorem bx_c1a_28 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_28.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_28.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_28 w0_c1a_28 w1_c1a_28 w2_c1a_28 w3_c1a_28 k0_c1a_28 k1_c1a_28 k2_c1a_28 k3_c1a_28 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_29 : Iv := ⟨(11/64), (3/16), (24429/100000), (1633/5000), (2863/10000), (176099/100000), (83699/50000), (171653/100000), (23/128)⟩
theorem ok_c1a_29 : okI P1 I_c1a_29 = true := by decide +kernel
theorem w0_c1a_29 : (iP1 P1 I_c1a_29 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_29 : check (.cut 2 .leaf .leaf) (iP1 P1 I_c1a_29 T_c1a) = true := by decide +kernel
theorem w1_c1a_29 : (iP2 P1 I_c1a_29 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_29 : check (.cut 2 .leaf .leaf) (iP2 P1 I_c1a_29 T_c1a) = true := by decide +kernel
theorem w2_c1a_29 : (iP3 P1 I_c1a_29 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_29 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P1 I_c1a_29 T_c1a) = true := by decide +kernel
theorem w3_c1a_29 : (iP4 P1 I_c1a_29 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_29 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P1 I_c1a_29 T_c1a) = true := by decide +kernel
theorem bx_c1a_29 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_29.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_29.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_29 w0_c1a_29 w1_c1a_29 w2_c1a_29 w3_c1a_29 k0_c1a_29 k1_c1a_29 k2_c1a_29 k3_c1a_29 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_30 : Iv := ⟨(5/32), (11/64), (872/3125), (16563/50000), (30551/100000), (18563/10000), (176099/100000), (723/400), (21/128)⟩
theorem ok_c1a_30 : okI P3 I_c1a_30 = true := by decide +kernel
theorem w0_c1a_30 : (iP1 P3 I_c1a_30 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_30 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P3 I_c1a_30 T_c1a) = true := by decide +kernel
theorem w1_c1a_30 : (iP2 P3 I_c1a_30 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_30 : check (.cut 2 .leaf .leaf) (iP2 P3 I_c1a_30 T_c1a) = true := by decide +kernel
theorem w2_c1a_30 : (iP3 P3 I_c1a_30 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_30 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P3 I_c1a_30 T_c1a) = true := by decide +kernel
theorem w3_c1a_30 : (iP4 P3 I_c1a_30 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_30 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P3 I_c1a_30 T_c1a) = true := by decide +kernel
theorem bx_c1a_30 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_30.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_30.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_30 w0_c1a_30 w1_c1a_30 w2_c1a_30 w3_c1a_30 k0_c1a_30 k1_c1a_30 k2_c1a_30 k3_c1a_30 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_31 : Iv := ⟨(5/32), (11/64), (30529/100000), (7173/20000), (16617/50000), (18563/10000), (176099/100000), (723/400), (21/128)⟩
theorem ok_c1a_31 : okI P4 I_c1a_31 = true := by decide +kernel
theorem w0_c1a_31 : (iP1 P4 I_c1a_31 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_31 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_c1a_31 T_c1a) = true := by decide +kernel
theorem w1_c1a_31 : (iP2 P4 I_c1a_31 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_31 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P4 I_c1a_31 T_c1a) = true := by decide +kernel
theorem w2_c1a_31 : (iP3 P4 I_c1a_31 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_31 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P4 I_c1a_31 T_c1a) = true := by decide +kernel
theorem w3_c1a_31 : (iP4 P4 I_c1a_31 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_31 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P4 I_c1a_31 T_c1a) = true := by decide +kernel
theorem bx_c1a_31 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_31.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_31.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_31 w0_c1a_31 w1_c1a_31 w2_c1a_31 w3_c1a_31 k0_c1a_31 k1_c1a_31 k2_c1a_31 k3_c1a_31 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_32 : Iv := ⟨(11/64), (3/16), (3031/10000), (35657/100000), (33021/100000), (176099/100000), (83699/50000), (171653/100000), (23/128)⟩
theorem ok_c1a_32 : okI P3 I_c1a_32 = true := by decide +kernel
theorem w0_c1a_32 : (iP1 P3 I_c1a_32 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_32 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P3 I_c1a_32 T_c1a) = true := by decide +kernel
theorem w1_c1a_32 : (iP2 P3 I_c1a_32 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_32 : check (.cut 2 .leaf .leaf) (iP2 P3 I_c1a_32 T_c1a) = true := by decide +kernel
theorem w2_c1a_32 : (iP3 P3 I_c1a_32 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_32 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P3 I_c1a_32 T_c1a) = true := by decide +kernel
theorem w3_c1a_32 : (iP4 P3 I_c1a_32 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_32 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P3 I_c1a_32 T_c1a) = true := by decide +kernel
theorem bx_c1a_32 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_32.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_32.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_32 w0_c1a_32 w1_c1a_32 w2_c1a_32 w3_c1a_32 k0_c1a_32 k1_c1a_32 k2_c1a_32 k3_c1a_32 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_33 : Iv := ⟨(11/64), (3/16), (16563/50000), (4821/12500), (17943/50000), (176099/100000), (83699/50000), (171653/100000), (23/128)⟩
theorem ok_c1a_33 : okI P4 I_c1a_33 = true := by decide +kernel
theorem w0_c1a_33 : (iP1 P4 I_c1a_33 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_33 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_c1a_33 T_c1a) = true := by decide +kernel
theorem w1_c1a_33 : (iP2 P4 I_c1a_33 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_33 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P4 I_c1a_33 T_c1a) = true := by decide +kernel
theorem w2_c1a_33 : (iP3 P4 I_c1a_33 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_33 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P4 I_c1a_33 T_c1a) = true := by decide +kernel
theorem w3_c1a_33 : (iP4 P4 I_c1a_33 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_33 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P4 I_c1a_33 T_c1a) = true := by decide +kernel
theorem bx_c1a_33 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_33.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_33.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_33 w0_c1a_33 w1_c1a_33 w2_c1a_33 w3_c1a_33 k0_c1a_33 k1_c1a_33 k2_c1a_33 k3_c1a_33 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_34 : Iv := ⟨(3/16), (13/64), (1319/5000), (198/625), (14533/50000), (83699/50000), (79697/50000), (32663/20000), (25/128)⟩
theorem ok_c1a_34 : okI P5 I_c1a_34 = true := by decide +kernel
theorem w0_c1a_34 : (iP1 P5 I_c1a_34 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_34 : check (.cut 2 .leaf .leaf) (iP1 P5 I_c1a_34 T_c1a) = true := by decide +kernel
theorem w1_c1a_34 : (iP2 P5 I_c1a_34 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_34 : check (.cut 2 .leaf .leaf) (iP2 P5 I_c1a_34 T_c1a) = true := by decide +kernel
theorem w2_c1a_34 : (iP3 P5 I_c1a_34 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_34 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P5 I_c1a_34 T_c1a) = true := by decide +kernel
theorem w3_c1a_34 : (iP4 P5 I_c1a_34 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_34 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P5 I_c1a_34 T_c1a) = true := by decide +kernel
theorem bx_c1a_34 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_34.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_34.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_34 w0_c1a_34 w1_c1a_34 w2_c1a_34 w3_c1a_34 k0_c1a_34 k1_c1a_34 k2_c1a_34 k3_c1a_34 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_35 : Iv := ⟨(3/16), (13/64), (29569/100000), (6991/20000), (323/1000), (83699/50000), (79697/50000), (32663/20000), (25/128)⟩
theorem ok_c1a_35 : okI P6 I_c1a_35 = true := by decide +kernel
theorem w0_c1a_35 : (iP1 P6 I_c1a_35 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_35 : check (.cut 2 .leaf .leaf) (iP1 P6 I_c1a_35 T_c1a) = true := by decide +kernel
theorem w1_c1a_35 : (iP2 P6 I_c1a_35 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_35 : check (.cut 2 .leaf .leaf) (iP2 P6 I_c1a_35 T_c1a) = true := by decide +kernel
theorem w2_c1a_35 : (iP3 P6 I_c1a_35 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_35 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P6 I_c1a_35 T_c1a) = true := by decide +kernel
theorem w3_c1a_35 : (iP4 P6 I_c1a_35 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_35 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P6 I_c1a_35 T_c1a) = true := by decide +kernel
theorem bx_c1a_35 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_35.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_35.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_35 w0_c1a_35 w1_c1a_35 w2_c1a_35 w3_c1a_35 k0_c1a_35 k1_c1a_35 k2_c1a_35 k3_c1a_35 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_36 : Iv := ⟨(13/64), (7/32), (14147/50000), (33747/100000), (31059/100000), (79697/50000), (151983/100000), (155619/100000), (27/128)⟩
theorem ok_c1a_36 : okI P5 I_c1a_36 = true := by decide +kernel
theorem w0_c1a_36 : (iP1 P5 I_c1a_36 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_36 : check (.cut 2 .leaf .leaf) (iP1 P5 I_c1a_36 T_c1a) = true := by decide +kernel
theorem w1_c1a_36 : (iP2 P5 I_c1a_36 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_36 : check (.cut 2 .leaf .leaf) (iP2 P5 I_c1a_36 T_c1a) = true := by decide +kernel
theorem w2_c1a_36 : (iP3 P5 I_c1a_36 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_36 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 (.cut 2 .leaf (.cut 1 .leaf .leaf)) .leaf)) (iP3 P5 I_c1a_36 T_c1a) = true := by decide +kernel
theorem w3_c1a_36 : (iP4 P5 I_c1a_36 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_36 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf)) (iP4 P5 I_c1a_36 T_c1a) = true := by decide +kernel
theorem bx_c1a_36 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_36.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_36.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_36 w0_c1a_36 w1_c1a_36 w2_c1a_36 w3_c1a_36 k0_c1a_36 k1_c1a_36 k2_c1a_36 k3_c1a_36 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_37 : Iv := ⟨(13/64), (7/32), (198/625), (37199/100000), (34479/100000), (79697/50000), (151983/100000), (155619/100000), (27/128)⟩
theorem ok_c1a_37 : okI P6 I_c1a_37 = true := by decide +kernel
theorem w0_c1a_37 : (iP1 P6 I_c1a_37 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_37 : check (.cut 2 .leaf .leaf) (iP1 P6 I_c1a_37 T_c1a) = true := by decide +kernel
theorem w1_c1a_37 : (iP2 P6 I_c1a_37 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_37 : check (.cut 2 .leaf .leaf) (iP2 P6 I_c1a_37 T_c1a) = true := by decide +kernel
theorem w2_c1a_37 : (iP3 P6 I_c1a_37 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_37 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P6 I_c1a_37 T_c1a) = true := by decide +kernel
theorem w3_c1a_37 : (iP4 P6 I_c1a_37 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_37 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P6 I_c1a_37 T_c1a) = true := by decide +kernel
theorem bx_c1a_37 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_37.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_37.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_37 w0_c1a_37 w1_c1a_37 w2_c1a_37 w3_c1a_37 k0_c1a_37 k1_c1a_37 k2_c1a_37 k3_c1a_37 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_38 : Iv := ⟨(7/32), (15/64), (7543/25000), (8943/25000), (33013/100000), (151983/100000), (36271/25000), (148473/100000), (29/128)⟩
theorem ok_c1a_38 : okI P5 I_c1a_38 = true := by decide +kernel
theorem w0_c1a_38 : (iP1 P5 I_c1a_38 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_38 : check (.cut 2 .leaf .leaf) (iP1 P5 I_c1a_38 T_c1a) = true := by decide +kernel
theorem w1_c1a_38 : (iP2 P5 I_c1a_38 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_38 : check (.cut 2 .leaf .leaf) (iP2 P5 I_c1a_38 T_c1a) = true := by decide +kernel
theorem w2_c1a_38 : (iP3 P5 I_c1a_38 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_38 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf)) (iP3 P5 I_c1a_38 T_c1a) = true := by decide +kernel
theorem w3_c1a_38 : (iP4 P5 I_c1a_38 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_38 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf)) (iP4 P5 I_c1a_38 T_c1a) = true := by decide +kernel
theorem bx_c1a_38 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_38.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_38.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_38 w0_c1a_38 w1_c1a_38 w2_c1a_38 w3_c1a_38 k0_c1a_38 k1_c1a_38 k2_c1a_38 k3_c1a_38 M lo hi Y0 he0 he1 x0 x1 hr hw
end FPL.Disp.Mixed.Window
