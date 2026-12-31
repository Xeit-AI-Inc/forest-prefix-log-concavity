import FPL.Disp.Mixed.Data

/-!
# 5.6(b) (computation) on [1.61, 2.51], part 019

Kernel checks of cells of the certificate of `FPL/Disp/Mixed/Window.lean`: on each cell four polynomials are positive.

S is claimed, not established.
-/

namespace FPL.Disp.Mixed.Window
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
def I_b30_19 : Iv := ⟨(15/128), (1/8), (2703/12500), (6281/25000), (23391/100000), (214399/100000), (41589/20000), (105559/50000), (31/256)⟩
theorem ok_b30_19 : okI P3 I_b30_19 = true := by decide +kernel
theorem w0_b30_19 : (iP1 P3 I_b30_19 T_b30).wf = true := by decide +kernel
theorem k0_b30_19 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P3 I_b30_19 T_b30) = true := by decide +kernel
theorem w1_b30_19 : (iP2 P3 I_b30_19 T_b30).wf = true := by decide +kernel
theorem k1_b30_19 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P3 I_b30_19 T_b30) = true := by decide +kernel
theorem w2_b30_19 : (iP3 P3 I_b30_19 T_b30).wf = true := by decide +kernel
theorem k2_b30_19 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P3 I_b30_19 T_b30) = true := by decide +kernel
theorem w3_b30_19 : (iP4 P3 I_b30_19 T_b30).wf = true := by decide +kernel
theorem k3_b30_19 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P3 I_b30_19 T_b30) = true := by decide +kernel
theorem bx_b30_19 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_19.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_19.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_19 w0_b30_19 w1_b30_19 w2_b30_19 w3_b30_19 k0_b30_19 k1_b30_19 k2_b30_19 k3_b30_19 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_20 : Iv := ⟨(15/128), (1/8), (11863/50000), (3411/12500), (6381/25000), (214399/100000), (41589/20000), (105559/50000), (31/256)⟩
theorem ok_b30_20 : okI P4 I_b30_20 = true := by decide +kernel
theorem w0_b30_20 : (iP1 P4 I_b30_20 T_b30).wf = true := by decide +kernel
theorem k0_b30_20 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_b30_20 T_b30) = true := by decide +kernel
theorem w1_b30_20 : (iP2 P4 I_b30_20 T_b30).wf = true := by decide +kernel
theorem k1_b30_20 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P4 I_b30_20 T_b30) = true := by decide +kernel
theorem w2_b30_20 : (iP3 P4 I_b30_20 T_b30).wf = true := by decide +kernel
theorem k2_b30_20 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP3 P4 I_b30_20 T_b30) = true := by decide +kernel
theorem w3_b30_20 : (iP4 P4 I_b30_20 T_b30).wf = true := by decide +kernel
theorem k3_b30_20 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP4 P4 I_b30_20 T_b30) = true := by decide +kernel
theorem bx_b30_20 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_20.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_20.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_20 w0_b30_20 w1_b30_20 w2_b30_20 w3_b30_20 k0_b30_20 k1_b30_20 k2_b30_20 k3_b30_20 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_21 : Iv := ⟨(1/8), (17/128), (573/3125), (3023/12500), (2663/12500), (41589/20000), (100941/50000), (102433/50000), (33/256)⟩
theorem ok_b30_21 : okI P1 I_b30_21 = true := by decide +kernel
theorem w0_b30_21 : (iP1 P1 I_b30_21 T_b30).wf = true := by decide +kernel
theorem k0_b30_21 : check (.cut 2 .leaf .leaf) (iP1 P1 I_b30_21 T_b30) = true := by decide +kernel
theorem w1_b30_21 : (iP2 P1 I_b30_21 T_b30).wf = true := by decide +kernel
theorem k1_b30_21 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P1 I_b30_21 T_b30) = true := by decide +kernel
theorem w2_b30_21 : (iP3 P1 I_b30_21 T_b30).wf = true := by decide +kernel
theorem k2_b30_21 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P1 I_b30_21 T_b30) = true := by decide +kernel
theorem w3_b30_21 : (iP4 P1 I_b30_21 T_b30).wf = true := by decide +kernel
theorem k3_b30_21 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP4 P1 I_b30_21 T_b30) = true := by decide +kernel
theorem bx_b30_21 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_21.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_21.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_21 w0_b30_21 w1_b30_21 w2_b30_21 w3_b30_21 k0_b30_21 k1_b30_21 k2_b30_21 k3_b30_21 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_22 : Iv := ⟨(17/128), (9/64), (19377/100000), (25439/100000), (2807/12500), (100941/50000), (196167/100000), (99491/50000), (35/256)⟩
theorem ok_b30_22 : okI P1 I_b30_22 = true := by decide +kernel
theorem w0_b30_22 : (iP1 P1 I_b30_22 T_b30).wf = true := by decide +kernel
theorem k0_b30_22 : check (.cut 2 .leaf .leaf) (iP1 P1 I_b30_22 T_b30) = true := by decide +kernel
theorem w1_b30_22 : (iP2 P1 I_b30_22 T_b30).wf = true := by decide +kernel
theorem k1_b30_22 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P1 I_b30_22 T_b30) = true := by decide +kernel
theorem w2_b30_22 : (iP3 P1 I_b30_22 T_b30).wf = true := by decide +kernel
theorem k2_b30_22 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P1 I_b30_22 T_b30) = true := by decide +kernel
theorem w3_b30_22 : (iP4 P1 I_b30_22 T_b30).wf = true := by decide +kernel
theorem k3_b30_22 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP4 P1 I_b30_22 T_b30) = true := by decide +kernel
theorem bx_b30_22 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_22.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_22.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_22 w0_b30_22 w1_b30_22 w2_b30_22 w3_b30_22 k0_b30_22 k1_b30_22 k2_b30_22 k3_b30_22 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_23 : Iv := ⟨(9/64), (5/32), (2551/12500), (872/3125), (6057/25000), (196167/100000), (18563/10000), (95379/50000), (19/128)⟩
theorem ok_b30_23 : okI P1 I_b30_23 = true := by decide +kernel
theorem w0_b30_23 : (iP1 P1 I_b30_23 T_b30).wf = true := by decide +kernel
theorem k0_b30_23 : check (.cut 2 .leaf .leaf) (iP1 P1 I_b30_23 T_b30) = true := by decide +kernel
theorem w1_b30_23 : (iP2 P1 I_b30_23 T_b30).wf = true := by decide +kernel
theorem k1_b30_23 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP2 P1 I_b30_23 T_b30) = true := by decide +kernel
theorem w2_b30_23 : (iP3 P1 I_b30_23 T_b30).wf = true := by decide +kernel
theorem k2_b30_23 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P1 I_b30_23 T_b30) = true := by decide +kernel
theorem w3_b30_23 : (iP4 P1 I_b30_23 T_b30).wf = true := by decide +kernel
theorem k3_b30_23 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP4 P1 I_b30_23 T_b30) = true := by decide +kernel
theorem bx_b30_23 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_23.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_23.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_23 w0_b30_23 w1_b30_23 w2_b30_23 w3_b30_23 k0_b30_23 k1_b30_23 k2_b30_23 k3_b30_23 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_24 : Iv := ⟨(1/8), (17/128), (716/3125), (28769/100000), (5177/20000), (41589/20000), (100941/50000), (102433/50000), (33/256)⟩
theorem ok_b30_24 : okI P2 I_b30_24 = true := by decide +kernel
theorem w0_b30_24 : (iP1 P2 I_b30_24 T_b30).wf = true := by decide +kernel
theorem k0_b30_24 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_b30_24 T_b30) = true := by decide +kernel
theorem w1_b30_24 : (iP2 P2 I_b30_24 T_b30).wf = true := by decide +kernel
theorem k1_b30_24 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P2 I_b30_24 T_b30) = true := by decide +kernel
theorem w2_b30_24 : (iP3 P2 I_b30_24 T_b30).wf = true := by decide +kernel
theorem k2_b30_24 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP3 P2 I_b30_24 T_b30) = true := by decide +kernel
theorem w3_b30_24 : (iP4 P2 I_b30_24 T_b30).wf = true := by decide +kernel
theorem k3_b30_24 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP4 P2 I_b30_24 T_b30) = true := by decide +kernel
theorem bx_b30_24 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_24.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_24.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_24 w0_b30_24 w1_b30_24 w2_b30_24 w3_b30_24 k0_b30_24 k1_b30_24 k2_b30_24 k3_b30_24 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_25 : Iv := ⟨(17/128), (9/64), (3023/12500), (30229/100000), (13627/50000), (100941/50000), (196167/100000), (99491/50000), (35/256)⟩
theorem ok_b30_25 : okI P2 I_b30_25 = true := by decide +kernel
theorem w0_b30_25 : (iP1 P2 I_b30_25 T_b30).wf = true := by decide +kernel
theorem k0_b30_25 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_b30_25 T_b30) = true := by decide +kernel
theorem w1_b30_25 : (iP2 P2 I_b30_25 T_b30).wf = true := by decide +kernel
theorem k1_b30_25 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_b30_25 T_b30) = true := by decide +kernel
theorem w2_b30_25 : (iP3 P2 I_b30_25 T_b30).wf = true := by decide +kernel
theorem k2_b30_25 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P2 I_b30_25 T_b30) = true := by decide +kernel
theorem w3_b30_25 : (iP4 P2 I_b30_25 T_b30).wf = true := by decide +kernel
theorem k3_b30_25 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP4 P2 I_b30_25 T_b30) = true := by decide +kernel
theorem bx_b30_25 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_25.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_25.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_25 w0_b30_25 w1_b30_25 w2_b30_25 w3_b30_25 k0_b30_25 k1_b30_25 k2_b30_25 k3_b30_25 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_26 : Iv := ⟨(9/64), (5/32), (25439/100000), (33087/100000), (14669/50000), (196167/100000), (18563/10000), (95379/50000), (19/128)⟩
theorem ok_b30_26 : okI P2 I_b30_26 = true := by decide +kernel
theorem w0_b30_26 : (iP1 P2 I_b30_26 T_b30).wf = true := by decide +kernel
theorem k0_b30_26 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_b30_26 T_b30) = true := by decide +kernel
theorem w1_b30_26 : (iP2 P2 I_b30_26 T_b30).wf = true := by decide +kernel
theorem k1_b30_26 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_b30_26 T_b30) = true := by decide +kernel
theorem w2_b30_26 : (iP3 P2 I_b30_26 T_b30).wf = true := by decide +kernel
theorem k2_b30_26 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P2 I_b30_26 T_b30) = true := by decide +kernel
theorem w3_b30_26 : (iP4 P2 I_b30_26 T_b30).wf = true := by decide +kernel
theorem k3_b30_26 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP4 P2 I_b30_26 T_b30) = true := by decide +kernel
theorem bx_b30_26 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_26.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_26.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_26 w0_b30_26 w1_b30_26 w2_b30_26 w3_b30_26 k0_b30_26 k1_b30_26 k2_b30_26 k3_b30_26 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_27 : Iv := ⟨(5/32), (3/16), (22439/100000), (1633/5000), (27681/100000), (18563/10000), (83699/50000), (88049/50000), (11/64)⟩
theorem ok_b30_27 : okI P1 I_b30_27 = true := by decide +kernel
theorem w0_b30_27 : (iP1 P1 I_b30_27 T_b30).wf = true := by decide +kernel
theorem k0_b30_27 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P1 I_b30_27 T_b30) = true := by decide +kernel
theorem w1_b30_27 : (iP2 P1 I_b30_27 T_b30).wf = true := by decide +kernel
theorem k1_b30_27 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P1 I_b30_27 T_b30) = true := by decide +kernel
theorem w2_b30_27 : (iP3 P1 I_b30_27 T_b30).wf = true := by decide +kernel
theorem k2_b30_27 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P1 I_b30_27 T_b30) = true := by decide +kernel
theorem w3_b30_27 : (iP4 P1 I_b30_27 T_b30).wf = true := by decide +kernel
theorem k3_b30_27 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P1 I_b30_27 T_b30) = true := by decide +kernel
theorem bx_b30_27 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_27.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_27.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_27 w0_b30_27 w1_b30_27 w2_b30_27 w3_b30_27 k0_b30_27 k1_b30_27 k2_b30_27 k3_b30_27 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_28 : Iv := ⟨(5/32), (11/64), (872/3125), (7173/20000), (6393/20000), (18563/10000), (176099/100000), (723/400), (21/128)⟩
theorem ok_b30_28 : okI P2 I_b30_28 = true := by decide +kernel
theorem w0_b30_28 : (iP1 P2 I_b30_28 T_b30).wf = true := by decide +kernel
theorem k0_b30_28 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_b30_28 T_b30) = true := by decide +kernel
theorem w1_b30_28 : (iP2 P2 I_b30_28 T_b30).wf = true := by decide +kernel
theorem k1_b30_28 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_b30_28 T_b30) = true := by decide +kernel
theorem w2_b30_28 : (iP3 P2 I_b30_28 T_b30).wf = true := by decide +kernel
theorem k2_b30_28 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P2 I_b30_28 T_b30) = true := by decide +kernel
theorem w3_b30_28 : (iP4 P2 I_b30_28 T_b30).wf = true := by decide +kernel
theorem k3_b30_28 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P2 I_b30_28 T_b30) = true := by decide +kernel
theorem bx_b30_28 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_28.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_28.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_28 w0_b30_28 w1_b30_28 w2_b30_28 w3_b30_28 k0_b30_28 k1_b30_28 k2_b30_28 k3_b30_28 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_29 : Iv := ⟨(11/64), (3/16), (3031/10000), (4821/12500), (17263/50000), (176099/100000), (83699/50000), (171653/100000), (23/128)⟩
theorem ok_b30_29 : okI P2 I_b30_29 = true := by decide +kernel
theorem w0_b30_29 : (iP1 P2 I_b30_29 T_b30).wf = true := by decide +kernel
theorem k0_b30_29 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_b30_29 T_b30) = true := by decide +kernel
theorem w1_b30_29 : (iP2 P2 I_b30_29 T_b30).wf = true := by decide +kernel
theorem k1_b30_29 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_b30_29 T_b30) = true := by decide +kernel
theorem w2_b30_29 : (iP3 P2 I_b30_29 T_b30).wf = true := by decide +kernel
theorem k2_b30_29 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P2 I_b30_29 T_b30) = true := by decide +kernel
theorem w3_b30_29 : (iP4 P2 I_b30_29 T_b30).wf = true := by decide +kernel
theorem k3_b30_29 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P2 I_b30_29 T_b30) = true := by decide +kernel
theorem bx_b30_29 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_29.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_29.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_29 w0_b30_29 w1_b30_29 w2_b30_29 w3_b30_29 k0_b30_29 k1_b30_29 k2_b30_29 k3_b30_29 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_30 : Iv := ⟨(3/16), (1/4), (1319/5000), (41541/100000), (34249/100000), (83699/50000), (13863/10000), (75991/50000), (7/32)⟩
theorem ok_b30_30 : okI P1 I_b30_30 = true := by decide +kernel
theorem w0_b30_30 : (iP1 P1 I_b30_30 T_b30).wf = true := by decide +kernel
theorem k0_b30_30 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P1 I_b30_30 T_b30) = true := by decide +kernel
theorem w1_b30_30 : (iP2 P1 I_b30_30 T_b30).wf = true := by decide +kernel
theorem k1_b30_30 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P1 I_b30_30 T_b30) = true := by decide +kernel
theorem w2_b30_30 : (iP3 P1 I_b30_30 T_b30).wf = true := by decide +kernel
theorem k2_b30_30 : check (.cut 2 .leaf .leaf) (iP3 P1 I_b30_30 T_b30) = true := by decide +kernel
theorem w3_b30_30 : (iP4 P1 I_b30_30 T_b30).wf = true := by decide +kernel
theorem k3_b30_30 : check (.cut 2 .leaf .leaf) (iP4 P1 I_b30_30 T_b30) = true := by decide +kernel
theorem bx_b30_30 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_30.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_30.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_30 w0_b30_30 w1_b30_30 w2_b30_30 w3_b30_30 k0_b30_30 k1_b30_30 k2_b30_30 k3_b30_30 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_31 : Iv := ⟨(3/16), (7/32), (1633/5000), (10941/25000), (38367/100000), (83699/50000), (151983/100000), (159393/100000), (13/64)⟩
theorem ok_b30_31 : okI P2 I_b30_31 = true := by decide +kernel
theorem w0_b30_31 : (iP1 P2 I_b30_31 T_b30).wf = true := by decide +kernel
theorem k0_b30_31 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_b30_31 T_b30) = true := by decide +kernel
theorem w1_b30_31 : (iP2 P2 I_b30_31 T_b30).wf = true := by decide +kernel
theorem k1_b30_31 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_b30_31 T_b30) = true := by decide +kernel
theorem w2_b30_31 : (iP3 P2 I_b30_31 T_b30).wf = true := by decide +kernel
theorem k2_b30_31 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P2 I_b30_31 T_b30) = true := by decide +kernel
theorem w3_b30_31 : (iP4 P2 I_b30_31 T_b30).wf = true := by decide +kernel
theorem k3_b30_31 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P2 I_b30_31 T_b30) = true := by decide +kernel
theorem bx_b30_31 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_31.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_31.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_31 w0_b30_31 w1_b30_31 w2_b30_31 w3_b30_31 k0_b30_31 k1_b30_31 k2_b30_31 k3_b30_31 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_32 : Iv := ⟨(7/32), (1/4), (37199/100000), (1522/3125), (21559/50000), (151983/100000), (13863/10000), (145083/100000), (15/64)⟩
theorem ok_b30_32 : okI P2 I_b30_32 = true := by decide +kernel
theorem w0_b30_32 : (iP1 P2 I_b30_32 T_b30).wf = true := by decide +kernel
theorem k0_b30_32 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_b30_32 T_b30) = true := by decide +kernel
theorem w1_b30_32 : (iP2 P2 I_b30_32 T_b30).wf = true := by decide +kernel
theorem k1_b30_32 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_b30_32 T_b30) = true := by decide +kernel
theorem w2_b30_32 : (iP3 P2 I_b30_32 T_b30).wf = true := by decide +kernel
theorem k2_b30_32 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P2 I_b30_32 T_b30) = true := by decide +kernel
theorem w3_b30_32 : (iP4 P2 I_b30_32 T_b30).wf = true := by decide +kernel
theorem k3_b30_32 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P2 I_b30_32 T_b30) = true := by decide +kernel
theorem bx_b30_32 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_32.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_32.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_32 w0_b30_32 w1_b30_32 w2_b30_32 w3_b30_32 k0_b30_32 k1_b30_32 k2_b30_32 k3_b30_32 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_33 : Iv := ⟨(1/4), (5/16), (1353/4000), (49697/100000), (42077/100000), (13863/10000), (29079/25000), (2537/2000), (9/32)⟩
theorem ok_b30_33 : okI P1 I_b30_33 = true := by decide +kernel
theorem w0_b30_33 : (iP1 P1 I_b30_33 T_b30).wf = true := by decide +kernel
theorem k0_b30_33 : check (.cut 2 .leaf .leaf) (iP1 P1 I_b30_33 T_b30) = true := by decide +kernel
theorem w1_b30_33 : (iP2 P1 I_b30_33 T_b30).wf = true := by decide +kernel
theorem k1_b30_33 : check (.cut 2 .leaf .leaf) (iP2 P1 I_b30_33 T_b30) = true := by decide +kernel
theorem w2_b30_33 : (iP3 P1 I_b30_33 T_b30).wf = true := by decide +kernel
theorem k2_b30_33 : check (.cut 2 .leaf .leaf) (iP3 P1 I_b30_33 T_b30) = true := by decide +kernel
theorem w3_b30_33 : (iP4 P1 I_b30_33 T_b30).wf = true := by decide +kernel
theorem k3_b30_33 : check (.cut 2 .leaf .leaf) (iP4 P1 I_b30_33 T_b30) = true := by decide +kernel
theorem bx_b30_33 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_33.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_33.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_33 w0_b30_33 w1_b30_33 w2_b30_33 w3_b30_33 k0_b30_33 k1_b30_33 k2_b30_33 k3_b30_33 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_34 : Iv := ⟨(5/16), (3/8), (20377/50000), (52361/100000), (46727/100000), (29079/25000), (24521/25000), (106783/100000), (11/32)⟩
theorem ok_b30_34 : okI P5 I_b30_34 = true := by decide +kernel
theorem w0_b30_34 : (iP1 P5 I_b30_34 T_b30).wf = true := by decide +kernel
theorem k0_b30_34 : check (.cut 2 .leaf .leaf) (iP1 P5 I_b30_34 T_b30) = true := by decide +kernel
theorem w1_b30_34 : (iP2 P5 I_b30_34 T_b30).wf = true := by decide +kernel
theorem k1_b30_34 : check (.cut 2 .leaf .leaf) (iP2 P5 I_b30_34 T_b30) = true := by decide +kernel
theorem w2_b30_34 : (iP3 P5 I_b30_34 T_b30).wf = true := by decide +kernel
theorem k2_b30_34 : check (.cut 2 .leaf .leaf) (iP3 P5 I_b30_34 T_b30) = true := by decide +kernel
theorem w3_b30_34 : (iP4 P5 I_b30_34 T_b30).wf = true := by decide +kernel
theorem k3_b30_34 : check (.cut 2 .leaf .leaf) (iP4 P5 I_b30_34 T_b30) = true := by decide +kernel
theorem bx_b30_34 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_34.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_34.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_34 w0_b30_34 w1_b30_34 w2_b30_34 w3_b30_34 k0_b30_34 k1_b30_34 k2_b30_34 k3_b30_34 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_35 : Iv := ⟨(5/16), (11/32), (22663/50000), (53539/100000), (24759/50000), (29079/25000), (21357/20000), (22287/20000), (21/64)⟩
theorem ok_b30_35 : okI P6 I_b30_35 = true := by decide +kernel
theorem w0_b30_35 : (iP1 P6 I_b30_35 T_b30).wf = true := by decide +kernel
theorem k0_b30_35 : check (.cut 2 .leaf .leaf) (iP1 P6 I_b30_35 T_b30) = true := by decide +kernel
theorem w1_b30_35 : (iP2 P6 I_b30_35 T_b30).wf = true := by decide +kernel
theorem k1_b30_35 : check (.cut 2 .leaf .leaf) (iP2 P6 I_b30_35 T_b30) = true := by decide +kernel
theorem w2_b30_35 : (iP3 P6 I_b30_35 T_b30).wf = true := by decide +kernel
theorem k2_b30_35 : check (.cut 2 .leaf .leaf) (iP3 P6 I_b30_35 T_b30) = true := by decide +kernel
theorem w3_b30_35 : (iP4 P6 I_b30_35 T_b30).wf = true := by decide +kernel
theorem k3_b30_35 : check (.cut 2 .leaf .leaf) (iP4 P6 I_b30_35 T_b30) = true := by decide +kernel
theorem bx_b30_35 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_35.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_35.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_35 w0_b30_35 w1_b30_35 w2_b30_35 w3_b30_35 k0_b30_35 k1_b30_35 k2_b30_35 k3_b30_35 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_36 : Iv := ⟨(11/32), (3/8), (9781/20000), (28619/50000), (1329/2500), (21357/20000), (24521/25000), (51169/50000), (23/64)⟩
theorem ok_b30_36 : okI P6 I_b30_36 = true := by decide +kernel
theorem w0_b30_36 : (iP1 P6 I_b30_36 T_b30).wf = true := by decide +kernel
theorem k0_b30_36 : check (.cut 2 .leaf .leaf) (iP1 P6 I_b30_36 T_b30) = true := by decide +kernel
theorem w1_b30_36 : (iP2 P6 I_b30_36 T_b30).wf = true := by decide +kernel
theorem k1_b30_36 : check (.cut 2 .leaf .leaf) (iP2 P6 I_b30_36 T_b30) = true := by decide +kernel
theorem w2_b30_36 : (iP3 P6 I_b30_36 T_b30).wf = true := by decide +kernel
theorem k2_b30_36 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P6 I_b30_36 T_b30) = true := by decide +kernel
theorem w3_b30_36 : (iP4 P6 I_b30_36 T_b30).wf = true := by decide +kernel
theorem k3_b30_36 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P6 I_b30_36 T_b30) = true := by decide +kernel
theorem bx_b30_36 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_36.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_36.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_36 w0_b30_36 w1_b30_36 w2_b30_36 w3_b30_36 k0_b30_36 k1_b30_36 k2_b30_36 k3_b30_36 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_37 : Iv := ⟨(1/4), (9/32), (41541/100000), (53411/100000), (47653/100000), (13863/10000), (31713/25000), (66283/50000), (17/64)⟩
theorem ok_b30_37 : okI P2 I_b30_37 = true := by decide +kernel
theorem w0_b30_37 : (iP1 P2 I_b30_37 T_b30).wf = true := by decide +kernel
theorem k0_b30_37 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_b30_37 T_b30) = true := by decide +kernel
theorem w1_b30_37 : (iP2 P2 I_b30_37 T_b30).wf = true := by decide +kernel
theorem k1_b30_37 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_b30_37 T_b30) = true := by decide +kernel
theorem w2_b30_37 : (iP3 P2 I_b30_37 T_b30).wf = true := by decide +kernel
theorem k2_b30_37 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P2 I_b30_37 T_b30) = true := by decide +kernel
theorem w3_b30_37 : (iP4 P2 I_b30_37 T_b30).wf = true := by decide +kernel
theorem k3_b30_37 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P2 I_b30_37 T_b30) = true := by decide +kernel
theorem bx_b30_37 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_37.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_37.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_37 w0_b30_37 w1_b30_37 w2_b30_37 w3_b30_37 k0_b30_37 k1_b30_37 k2_b30_37 k3_b30_37 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_38 : Iv := ⟨(9/32), (5/16), (22851/50000), (28953/50000), (6499/12500), (31713/25000), (29079/25000), (30361/25000), (19/64)⟩
theorem ok_b30_38 : okI P2 I_b30_38 = true := by decide +kernel
theorem w0_b30_38 : (iP1 P2 I_b30_38 T_b30).wf = true := by decide +kernel
theorem k0_b30_38 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_b30_38 T_b30) = true := by decide +kernel
theorem w1_b30_38 : (iP2 P2 I_b30_38 T_b30).wf = true := by decide +kernel
theorem k1_b30_38 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_b30_38 T_b30) = true := by decide +kernel
theorem w2_b30_38 : (iP3 P2 I_b30_38 T_b30).wf = true := by decide +kernel
theorem k2_b30_38 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P2 I_b30_38 T_b30) = true := by decide +kernel
theorem w3_b30_38 : (iP4 P2 I_b30_38 T_b30).wf = true := by decide +kernel
theorem k3_b30_38 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P2 I_b30_38 T_b30) = true := by decide +kernel
theorem bx_b30_38 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_38.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_38.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_38 w0_b30_38 w1_b30_38 w2_b30_38 w3_b30_38 k0_b30_38 k1_b30_38 k2_b30_38 k3_b30_38 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_39 : Iv := ⟨(5/16), (11/32), (49697/100000), (57967/100000), (53919/100000), (29079/25000), (21357/20000), (22287/20000), (21/64)⟩
theorem ok_b30_39 : okI P3 I_b30_39 = true := by decide +kernel
theorem w0_b30_39 : (iP1 P3 I_b30_39 T_b30).wf = true := by decide +kernel
theorem k0_b30_39 : check (.cut 2 .leaf .leaf) (iP1 P3 I_b30_39 T_b30) = true := by decide +kernel
theorem w1_b30_39 : (iP2 P3 I_b30_39 T_b30).wf = true := by decide +kernel
theorem k1_b30_39 : check (.cut 2 .leaf .leaf) (iP2 P3 I_b30_39 T_b30) = true := by decide +kernel
theorem w2_b30_39 : (iP3 P3 I_b30_39 T_b30).wf = true := by decide +kernel
theorem k2_b30_39 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P3 I_b30_39 T_b30) = true := by decide +kernel
theorem w3_b30_39 : (iP4 P3 I_b30_39 T_b30).wf = true := by decide +kernel
theorem k3_b30_39 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P3 I_b30_39 T_b30) = true := by decide +kernel
theorem bx_b30_39 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_39.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_39.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_39 w0_b30_39 w1_b30_39 w2_b30_39 w3_b30_39 k0_b30_39 k1_b30_39 k2_b30_39 k3_b30_39 M lo hi Y0 he0 he1 x0 x1 hr hw
end FPL.Disp.Mixed.Window
