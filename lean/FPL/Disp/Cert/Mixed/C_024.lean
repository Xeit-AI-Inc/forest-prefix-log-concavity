import FPL.Disp.Mixed.Data

/-!
# 5.6(b) (computation) on [1.61, 2.51], part 024

Kernel checks of cells of the certificate of `FPL/Disp/Mixed/Window.lean`: on each cell four polynomials are positive.

S is claimed, not established.
-/

namespace FPL.Disp.Mixed.Window
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
def I_a31_22 : Iv := ⟨(7/32), (1/4), (37199/100000), (1522/3125), (21559/50000), (151983/100000), (13863/10000), (145083/100000), (15/64)⟩
theorem ok_a31_22 : okI P2 I_a31_22 = true := by decide +kernel
theorem w0_a31_22 : (iP1 P2 I_a31_22 T_a31).wf = true := by decide +kernel
theorem k0_a31_22 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_a31_22 T_a31) = true := by decide +kernel
theorem w1_a31_22 : (iP2 P2 I_a31_22 T_a31).wf = true := by decide +kernel
theorem k1_a31_22 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_a31_22 T_a31) = true := by decide +kernel
theorem w2_a31_22 : (iP3 P2 I_a31_22 T_a31).wf = true := by decide +kernel
theorem k2_a31_22 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P2 I_a31_22 T_a31) = true := by decide +kernel
theorem w3_a31_22 : (iP4 P2 I_a31_22 T_a31).wf = true := by decide +kernel
theorem k3_a31_22 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P2 I_a31_22 T_a31) = true := by decide +kernel
theorem bx_a31_22 {l Y x w1 w2 : ℝ} (M : MsgOk T_a31.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a31_22.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a31_22.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a31 l Y x w1 w2 :=
  int_sound ok_a31_22 w0_a31_22 w1_a31_22 w2_a31_22 w3_a31_22 k0_a31_22 k1_a31_22 k2_a31_22 k3_a31_22 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a31_23 : Iv := ⟨(1/4), (3/8), (1353/4000), (66333/100000), (10279/20000), (13863/10000), (24521/25000), (58157/50000), (5/16)⟩
theorem ok_a31_23 : okI P0 I_a31_23 = true := by decide +kernel
theorem w0_a31_23 : (iP1 P0 I_a31_23 T_a31).wf = true := by decide +kernel
theorem k0_a31_23 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_a31_23 T_a31) = true := by decide +kernel
theorem w1_a31_23 : (iP2 P0 I_a31_23 T_a31).wf = true := by decide +kernel
theorem k1_a31_23 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 1 (.cut 1 (.cut 1 .leaf .leaf) .leaf) .leaf) (.cut 1 (.cut 1 .leaf .leaf) .leaf))) .leaf) .leaf) (iP2 P0 I_a31_23 T_a31) = true := by decide +kernel
theorem w2_a31_23 : (iP3 P0 I_a31_23 T_a31).wf = true := by decide +kernel
theorem k2_a31_23 : check (.cut 2 .leaf .leaf) (iP3 P0 I_a31_23 T_a31) = true := by decide +kernel
theorem w3_a31_23 : (iP4 P0 I_a31_23 T_a31).wf = true := by decide +kernel
theorem k3_a31_23 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 1 (.cut 1 .leaf .leaf) .leaf) (.cut 1 .leaf .leaf))) .leaf) .leaf) (iP4 P0 I_a31_23 T_a31) = true := by decide +kernel
theorem bx_a31_23 {l Y x w1 w2 : ℝ} (M : MsgOk T_a31.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a31_23.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a31_23.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a31 l Y x w1 w2 :=
  int_sound ok_a31_23 w0_a31_23 w1_a31_23 w2_a31_23 w3_a31_23 k0_a31_23 k1_a31_23 k2_a31_23 k3_a31_23 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a31_24 : Iv := ⟨(3/8), (1/2), (23617/50000), (40657/50000), (1643/2500), (24521/25000), (13863/20000), (82667/100000), (7/16)⟩
theorem ok_a31_24 : okI P0 I_a31_24 = true := by decide +kernel
theorem w0_a31_24 : (iP1 P0 I_a31_24 T_a31).wf = true := by decide +kernel
theorem k0_a31_24 : check (.cut 2 .leaf .leaf) (iP1 P0 I_a31_24 T_a31) = true := by decide +kernel
theorem w1_a31_24 : (iP2 P0 I_a31_24 T_a31).wf = true := by decide +kernel
theorem k1_a31_24 : check (.cut 2 .leaf .leaf) (iP2 P0 I_a31_24 T_a31) = true := by decide +kernel
theorem w2_a31_24 : (iP3 P0 I_a31_24 T_a31).wf = true := by decide +kernel
theorem k2_a31_24 : check .leaf (iP3 P0 I_a31_24 T_a31) = true := by decide +kernel
theorem w3_a31_24 : (iP4 P0 I_a31_24 T_a31).wf = true := by decide +kernel
theorem k3_a31_24 : check .leaf (iP4 P0 I_a31_24 T_a31) = true := by decide +kernel
theorem bx_a31_24 {l Y x w1 w2 : ℝ} (M : MsgOk T_a31.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a31_24.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a31_24.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a31 l Y x w1 w2 :=
  int_sound ok_a31_24 w0_a31_24 w1_a31_24 w2_a31_24 w3_a31_24 k0_a31_24 k1_a31_24 k2_a31_24 k3_a31_24 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a31_25 : Iv := ⟨(1/2), (5/8), (11811/20000), (94341/100000), (9781/12500), (13863/20000), (47001/100000), (1798/3125), (9/16)⟩
theorem ok_a31_25 : okI P0 I_a31_25 = true := by decide +kernel
theorem w0_a31_25 : (iP1 P0 I_a31_25 T_a31).wf = true := by decide +kernel
theorem k0_a31_25 : check .leaf (iP1 P0 I_a31_25 T_a31) = true := by decide +kernel
theorem w1_a31_25 : (iP2 P0 I_a31_25 T_a31).wf = true := by decide +kernel
theorem k1_a31_25 : check .leaf (iP2 P0 I_a31_25 T_a31) = true := by decide +kernel
theorem w2_a31_25 : (iP3 P0 I_a31_25 T_a31).wf = true := by decide +kernel
theorem k2_a31_25 : check .leaf (iP3 P0 I_a31_25 T_a31) = true := by decide +kernel
theorem w3_a31_25 : (iP4 P0 I_a31_25 T_a31).wf = true := by decide +kernel
theorem k3_a31_25 : check .leaf (iP4 P0 I_a31_25 T_a31) = true := by decide +kernel
theorem bx_a31_25 {l Y x w1 w2 : ℝ} (M : MsgOk T_a31.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a31_25.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a31_25.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a31 l Y x w1 w2 :=
  int_sound ok_a31_25 w0_a31_25 w1_a31_25 w2_a31_25 w3_a31_25 k0_a31_25 k1_a31_25 k2_a31_25 k3_a31_25 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a31_26 : Iv := ⟨(5/8), (3/4), (34813/50000), (21173/20000), (4469/5000), (47001/100000), (28769/100000), (37469/100000), (11/16)⟩
theorem ok_a31_26 : okI P0 I_a31_26 = true := by decide +kernel
theorem w0_a31_26 : (iP1 P0 I_a31_26 T_a31).wf = true := by decide +kernel
theorem k0_a31_26 : check .leaf (iP1 P0 I_a31_26 T_a31) = true := by decide +kernel
theorem w1_a31_26 : (iP2 P0 I_a31_26 T_a31).wf = true := by decide +kernel
theorem k1_a31_26 : check .leaf (iP2 P0 I_a31_26 T_a31) = true := by decide +kernel
theorem w2_a31_26 : (iP3 P0 I_a31_26 T_a31).wf = true := by decide +kernel
theorem k2_a31_26 : check .leaf (iP3 P0 I_a31_26 T_a31) = true := by decide +kernel
theorem w3_a31_26 : (iP4 P0 I_a31_26 T_a31).wf = true := by decide +kernel
theorem k3_a31_26 : check .leaf (iP4 P0 I_a31_26 T_a31) = true := by decide +kernel
theorem bx_a31_26 {l Y x w1 w2 : ℝ} (M : MsgOk T_a31.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a31_26.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a31_26.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a31 l Y x w1 w2 :=
  int_sound ok_a31_26 w0_a31_26 w1_a31_26 w2_a31_26 w3_a31_26 k0_a31_26 k1_a31_26 k2_a31_26 k3_a31_26 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a31_27 : Iv := ⟨(3/4), (7/8), (15837/20000), (116197/100000), (19879/20000), (28769/100000), (6677/50000), (20763/100000), (13/16)⟩
theorem ok_a31_27 : okI P0 I_a31_27 = true := by decide +kernel
theorem w0_a31_27 : (iP1 P0 I_a31_27 T_a31).wf = true := by decide +kernel
theorem k0_a31_27 : check .leaf (iP1 P0 I_a31_27 T_a31) = true := by decide +kernel
theorem w1_a31_27 : (iP2 P0 I_a31_27 T_a31).wf = true := by decide +kernel
theorem k1_a31_27 : check .leaf (iP2 P0 I_a31_27 T_a31) = true := by decide +kernel
theorem w2_a31_27 : (iP3 P0 I_a31_27 T_a31).wf = true := by decide +kernel
theorem k2_a31_27 : check .leaf (iP3 P0 I_a31_27 T_a31) = true := by decide +kernel
theorem w3_a31_27 : (iP4 P0 I_a31_27 T_a31).wf = true := by decide +kernel
theorem k3_a31_27 : check .leaf (iP4 P0 I_a31_27 T_a31) = true := by decide +kernel
theorem bx_a31_27 {l Y x w1 w2 : ℝ} (M : MsgOk T_a31.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a31_27.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a31_27.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a31 l Y x w1 w2 :=
  int_sound ok_a31_27 w0_a31_27 w1_a31_27 w2_a31_27 w3_a31_27 k0_a31_27 k1_a31_27 k2_a31_27 k3_a31_27 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a31_28 : Iv := ⟨(7/8), (1), (8791/10000), (125561/100000), (108499/100000), (6677/50000), (0), (0), (1)⟩
theorem ok_a31_28 : okI P0 I_a31_28 = true := by decide +kernel
theorem w0_a31_28 : (iP1 P0 I_a31_28 T_a31).wf = true := by decide +kernel
theorem k0_a31_28 : check .leaf (iP1 P0 I_a31_28 T_a31) = true := by decide +kernel
theorem w1_a31_28 : (iP2 P0 I_a31_28 T_a31).wf = true := by decide +kernel
theorem k1_a31_28 : check .leaf (iP2 P0 I_a31_28 T_a31) = true := by decide +kernel
theorem w2_a31_28 : (iP3 P0 I_a31_28 T_a31).wf = true := by decide +kernel
theorem k2_a31_28 : check .leaf (iP3 P0 I_a31_28 T_a31) = true := by decide +kernel
theorem w3_a31_28 : (iP4 P0 I_a31_28 T_a31).wf = true := by decide +kernel
theorem k3_a31_28 : check .leaf (iP4 P0 I_a31_28 T_a31) = true := by decide +kernel
theorem bx_a31_28 {l Y x w1 w2 : ℝ} (M : MsgOk T_a31.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a31_28.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a31_28.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a31 l Y x w1 w2 :=
  int_sound ok_a31_28 w0_a31_28 w1_a31_28 w2_a31_28 w3_a31_28 k0_a31_28 k1_a31_28 k2_a31_28 k3_a31_28 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b31_0 : Iv := ⟨(0), (1/512), (0), (61/12500), (123/50000), (0), (623833/100000), (77979/12500), (1)⟩
theorem ok_b31_0 : okT P0 I_b31_0 = true := by decide +kernel
theorem w0_b31_0 : (tP1 P0 I_b31_0 T_b31).wf = true := by decide +kernel
theorem k0_b31_0 : check .leaf (tP1 P0 I_b31_0 T_b31) = true := by decide +kernel
theorem w1_b31_0 : (tP2 P0 I_b31_0 T_b31).wf = true := by decide +kernel
theorem k1_b31_0 : check .leaf (tP2 P0 I_b31_0 T_b31) = true := by decide +kernel
theorem w2_b31_0 : (tP3 P0 I_b31_0 T_b31).wf = true := by decide +kernel
theorem k2_b31_0 : check .leaf (tP3 P0 I_b31_0 T_b31) = true := by decide +kernel
theorem w3_b31_0 : (tP4 P0 I_b31_0 T_b31).wf = true := by decide +kernel
theorem k3_b31_0 : check .leaf (tP4 P0 I_b31_0 T_b31) = true := by decide +kernel
theorem bx_b31_0 {l Y x w1 w2 : ℝ} (M : MsgOk T_b31.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he1 : Real.exp (-Y) ≤ (I_b31_0.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b31 l Y x w1 w2 :=
  tail_sound ok_b31_0 w0_b31_0 w1_b31_0 w2_b31_0 w3_b31_0 k0_b31_0 k1_b31_0 k2_b31_0 k3_b31_0 M lo hi Y0 he1 x0 x1 hr
def I_b31_1 : Iv := ⟨(1/512), (1/256), (313/100000), (39/4000), (323/50000), (623833/100000), (277259/50000), (116657/20000), (3/1024)⟩
theorem ok_b31_1 : okI P0 I_b31_1 = true := by decide +kernel
theorem w0_b31_1 : (iP1 P0 I_b31_1 T_b31).wf = true := by decide +kernel
theorem k0_b31_1 : check .leaf (iP1 P0 I_b31_1 T_b31) = true := by decide +kernel
theorem w1_b31_1 : (iP2 P0 I_b31_1 T_b31).wf = true := by decide +kernel
theorem k1_b31_1 : check .leaf (iP2 P0 I_b31_1 T_b31) = true := by decide +kernel
theorem w2_b31_1 : (iP3 P0 I_b31_1 T_b31).wf = true := by decide +kernel
theorem k2_b31_1 : check .leaf (iP3 P0 I_b31_1 T_b31) = true := by decide +kernel
theorem w3_b31_1 : (iP4 P0 I_b31_1 T_b31).wf = true := by decide +kernel
theorem k3_b31_1 : check .leaf (iP4 P0 I_b31_1 T_b31) = true := by decide +kernel
theorem bx_b31_1 {l Y x w1 w2 : ℝ} (M : MsgOk T_b31.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b31_1.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b31_1.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b31 l Y x w1 w2 :=
  int_sound ok_b31_1 w0_b31_1 w1_b31_1 w2_b31_1 w3_b31_1 k0_b31_1 k1_b31_1 k2_b31_1 k3_b31_1 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b31_2 : Iv := ⟨(1/256), (1/128), (313/50000), (1941/100000), (1287/100000), (277259/50000), (121301/25000), (513971/100000), (3/512)⟩
theorem ok_b31_2 : okI P0 I_b31_2 = true := by decide +kernel
theorem w0_b31_2 : (iP1 P0 I_b31_2 T_b31).wf = true := by decide +kernel
theorem k0_b31_2 : check .leaf (iP1 P0 I_b31_2 T_b31) = true := by decide +kernel
theorem w1_b31_2 : (iP2 P0 I_b31_2 T_b31).wf = true := by decide +kernel
theorem k1_b31_2 : check .leaf (iP2 P0 I_b31_2 T_b31) = true := by decide +kernel
theorem w2_b31_2 : (iP3 P0 I_b31_2 T_b31).wf = true := by decide +kernel
theorem k2_b31_2 : check .leaf (iP3 P0 I_b31_2 T_b31) = true := by decide +kernel
theorem w3_b31_2 : (iP4 P0 I_b31_2 T_b31).wf = true := by decide +kernel
theorem k3_b31_2 : check .leaf (iP4 P0 I_b31_2 T_b31) = true := by decide +kernel
theorem bx_b31_2 {l Y x w1 w2 : ℝ} (M : MsgOk T_b31.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b31_2.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b31_2.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b31 l Y x w1 w2 :=
  int_sound ok_b31_2 w0_b31_2 w1_b31_2 w2_b31_2 w3_b31_2 k0_b31_2 k1_b31_2 k2_b31_2 k3_b31_2 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b31_3 : Iv := ⟨(1/128), (1/64), (1249/100000), (1923/50000), (1279/50000), (121301/25000), (415889/100000), (27791/6250), (3/256)⟩
theorem ok_b31_3 : okI P0 I_b31_3 = true := by decide +kernel
theorem w0_b31_3 : (iP1 P0 I_b31_3 T_b31).wf = true := by decide +kernel
theorem k0_b31_3 : check .leaf (iP1 P0 I_b31_3 T_b31) = true := by decide +kernel
theorem w1_b31_3 : (iP2 P0 I_b31_3 T_b31).wf = true := by decide +kernel
theorem k1_b31_3 : check .leaf (iP2 P0 I_b31_3 T_b31) = true := by decide +kernel
theorem w2_b31_3 : (iP3 P0 I_b31_3 T_b31).wf = true := by decide +kernel
theorem k2_b31_3 : check .leaf (iP3 P0 I_b31_3 T_b31) = true := by decide +kernel
theorem w3_b31_3 : (iP4 P0 I_b31_3 T_b31).wf = true := by decide +kernel
theorem k3_b31_3 : check .leaf (iP4 P0 I_b31_3 T_b31) = true := by decide +kernel
theorem bx_b31_3 {l Y x w1 w2 : ℝ} (M : MsgOk T_b31.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b31_3.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b31_3.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b31 l Y x w1 w2 :=
  int_sound ok_b31_3 w0_b31_3 w1_b31_3 w2_b31_3 w3_b31_3 k0_b31_3 k1_b31_3 k2_b31_3 k3_b31_3 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b31_4 : Iv := ⟨(1/64), (1/32), (621/25000), (7551/100000), (5051/100000), (415889/100000), (173287/50000), (375341/100000), (3/128)⟩
theorem ok_b31_4 : okI P0 I_b31_4 = true := by decide +kernel
theorem w0_b31_4 : (iP1 P0 I_b31_4 T_b31).wf = true := by decide +kernel
theorem k0_b31_4 : check (.cut 2 .leaf .leaf) (iP1 P0 I_b31_4 T_b31) = true := by decide +kernel
theorem w1_b31_4 : (iP2 P0 I_b31_4 T_b31).wf = true := by decide +kernel
theorem k1_b31_4 : check (.cut 2 .leaf .leaf) (iP2 P0 I_b31_4 T_b31) = true := by decide +kernel
theorem w2_b31_4 : (iP3 P0 I_b31_4 T_b31).wf = true := by decide +kernel
theorem k2_b31_4 : check .leaf (iP3 P0 I_b31_4 T_b31) = true := by decide +kernel
theorem w3_b31_4 : (iP4 P0 I_b31_4 T_b31).wf = true := by decide +kernel
theorem k3_b31_4 : check .leaf (iP4 P0 I_b31_4 T_b31) = true := by decide +kernel
theorem bx_b31_4 {l Y x w1 w2 : ℝ} (M : MsgOk T_b31.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b31_4.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b31_4.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b31 l Y x w1 w2 :=
  int_sound ok_b31_4 w0_b31_4 w1_b31_4 w2_b31_4 w3_b31_4 k0_b31_4 k1_b31_4 k2_b31_4 k3_b31_4 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b31_5 : Iv := ⟨(1/32), (1/16), (1227/25000), (3643/25000), (4929/50000), (173287/50000), (13863/5000), (153013/50000), (3/64)⟩
theorem ok_b31_5 : okI P0 I_b31_5 = true := by decide +kernel
theorem w0_b31_5 : (iP1 P0 I_b31_5 T_b31).wf = true := by decide +kernel
theorem k0_b31_5 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_b31_5 T_b31) = true := by decide +kernel
theorem w1_b31_5 : (iP2 P0 I_b31_5 T_b31).wf = true := by decide +kernel
theorem k1_b31_5 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P0 I_b31_5 T_b31) = true := by decide +kernel
theorem w2_b31_5 : (iP3 P0 I_b31_5 T_b31).wf = true := by decide +kernel
theorem k2_b31_5 : check (.cut 2 .leaf .leaf) (iP3 P0 I_b31_5 T_b31) = true := by decide +kernel
theorem w3_b31_5 : (iP4 P0 I_b31_5 T_b31).wf = true := by decide +kernel
theorem k3_b31_5 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP4 P0 I_b31_5 T_b31) = true := by decide +kernel
theorem bx_b31_5 {l Y x w1 w2 : ℝ} (M : MsgOk T_b31.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b31_5.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b31_5.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b31 l Y x w1 w2 :=
  int_sound ok_b31_5 w0_b31_5 w1_b31_5 w2_b31_5 w3_b31_5 k0_b31_5 k1_b31_5 k2_b31_5 k3_b31_5 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b31_6 : Iv := ⟨(1/16), (5/64), (9587/100000), (3581/20000), (6917/50000), (13863/5000), (50989/20000), (6637/2500), (9/128)⟩
theorem ok_b31_6 : okI P0 I_b31_6 = true := by decide +kernel
theorem w0_b31_6 : (iP1 P0 I_b31_6 T_b31).wf = true := by decide +kernel
theorem k0_b31_6 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_b31_6 T_b31) = true := by decide +kernel
theorem w1_b31_6 : (iP2 P0 I_b31_6 T_b31).wf = true := by decide +kernel
theorem k1_b31_6 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P0 I_b31_6 T_b31) = true := by decide +kernel
theorem w2_b31_6 : (iP3 P0 I_b31_6 T_b31).wf = true := by decide +kernel
theorem k2_b31_6 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P0 I_b31_6 T_b31) = true := by decide +kernel
theorem w3_b31_6 : (iP4 P0 I_b31_6 T_b31).wf = true := by decide +kernel
theorem k3_b31_6 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P0 I_b31_6 T_b31) = true := by decide +kernel
theorem bx_b31_6 {l Y x w1 w2 : ℝ} (M : MsgOk T_b31.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b31_6.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b31_6.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b31 l Y x w1 w2 :=
  int_sound ok_b31_6 w0_b31_6 w1_b31_6 w2_b31_6 w3_b31_6 k0_b31_6 k1_b31_6 k2_b31_6 k3_b31_6 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b31_7 : Iv := ⟨(5/64), (11/128), (11847/100000), (4883/25000), (3941/25000), (50989/20000), (122707/50000), (50013/20000), (21/256)⟩
theorem ok_b31_7 : okI P0 I_b31_7 = true := by decide +kernel
theorem w0_b31_7 : (iP1 P0 I_b31_7 T_b31).wf = true := by decide +kernel
theorem k0_b31_7 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_b31_7 T_b31) = true := by decide +kernel
theorem w1_b31_7 : (iP2 P0 I_b31_7 T_b31).wf = true := by decide +kernel
theorem k1_b31_7 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P0 I_b31_7 T_b31) = true := by decide +kernel
theorem w2_b31_7 : (iP3 P0 I_b31_7 T_b31).wf = true := by decide +kernel
theorem k2_b31_7 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P0 I_b31_7 T_b31) = true := by decide +kernel
theorem w3_b31_7 : (iP4 P0 I_b31_7 T_b31).wf = true := by decide +kernel
theorem k3_b31_7 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP4 P0 I_b31_7 T_b31) = true := by decide +kernel
theorem bx_b31_7 {l Y x w1 w2 : ℝ} (M : MsgOk T_b31.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b31_7.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b31_7.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b31 l Y x w1 w2 :=
  int_sound ok_b31_7 w0_b31_7 w1_b31_7 w2_b31_7 w3_b31_7 k0_b31_7 k1_b31_7 k2_b31_7 k3_b31_7 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b31_8 : Iv := ⟨(11/128), (3/32), (6479/50000), (5283/25000), (1713/10000), (122707/50000), (236713/100000), (30121/12500), (23/256)⟩
theorem ok_b31_8 : okI P0 I_b31_8 = true := by decide +kernel
theorem w0_b31_8 : (iP1 P0 I_b31_8 T_b31).wf = true := by decide +kernel
theorem k0_b31_8 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_b31_8 T_b31) = true := by decide +kernel
theorem w1_b31_8 : (iP2 P0 I_b31_8 T_b31).wf = true := by decide +kernel
theorem k1_b31_8 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP2 P0 I_b31_8 T_b31) = true := by decide +kernel
theorem w2_b31_8 : (iP3 P0 I_b31_8 T_b31).wf = true := by decide +kernel
theorem k2_b31_8 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P0 I_b31_8 T_b31) = true := by decide +kernel
theorem w3_b31_8 : (iP4 P0 I_b31_8 T_b31).wf = true := by decide +kernel
theorem k3_b31_8 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP4 P0 I_b31_8 T_b31) = true := by decide +kernel
theorem bx_b31_8 {l Y x w1 w2 : ℝ} (M : MsgOk T_b31.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b31_8.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b31_8.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b31 l Y x w1 w2 :=
  int_sound ok_b31_8 w0_b31_8 w1_b31_8 w2_b31_8 w3_b31_8 k0_b31_8 k1_b31_8 k2_b31_8 k3_b31_8 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b31_9 : Iv := ⟨(3/32), (7/64), (14057/100000), (20319/100000), (8619/50000), (236713/100000), (110649/50000), (228707/100000), (13/128)⟩
theorem ok_b31_9 : okI P1 I_b31_9 = true := by decide +kernel
theorem w0_b31_9 : (iP1 P1 I_b31_9 T_b31).wf = true := by decide +kernel
theorem k0_b31_9 : check (.cut 2 .leaf .leaf) (iP1 P1 I_b31_9 T_b31) = true := by decide +kernel
theorem w1_b31_9 : (iP2 P1 I_b31_9 T_b31).wf = true := by decide +kernel
theorem k1_b31_9 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P1 I_b31_9 T_b31) = true := by decide +kernel
theorem w2_b31_9 : (iP3 P1 I_b31_9 T_b31).wf = true := by decide +kernel
theorem k2_b31_9 : check (.cut 2 .leaf .leaf) (iP3 P1 I_b31_9 T_b31) = true := by decide +kernel
theorem w3_b31_9 : (iP4 P1 I_b31_9 T_b31).wf = true := by decide +kernel
theorem k3_b31_9 : check (.cut 2 .leaf .leaf) (iP4 P1 I_b31_9 T_b31) = true := by decide +kernel
theorem bx_b31_9 {l Y x w1 w2 : ℝ} (M : MsgOk T_b31.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b31_9.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b31_9.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b31 l Y x w1 w2 :=
  int_sound ok_b31_9 w0_b31_9 w1_b31_9 w2_b31_9 w3_b31_9 k0_b31_9 k1_b31_9 k2_b31_9 k3_b31_9 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b31_10 : Iv := ⟨(3/32), (13/128), (17657/100000), (22707/100000), (4043/20000), (236713/100000), (228709/100000), (232629/100000), (25/256)⟩
theorem ok_b31_10 : okI P2 I_b31_10 = true := by decide +kernel
theorem w0_b31_10 : (iP1 P2 I_b31_10 T_b31).wf = true := by decide +kernel
theorem k0_b31_10 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_b31_10 T_b31) = true := by decide +kernel
theorem w1_b31_10 : (iP2 P2 I_b31_10 T_b31).wf = true := by decide +kernel
theorem k1_b31_10 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP2 P2 I_b31_10 T_b31) = true := by decide +kernel
theorem w2_b31_10 : (iP3 P2 I_b31_10 T_b31).wf = true := by decide +kernel
theorem k2_b31_10 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P2 I_b31_10 T_b31) = true := by decide +kernel
theorem w3_b31_10 : (iP4 P2 I_b31_10 T_b31).wf = true := by decide +kernel
theorem k3_b31_10 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP4 P2 I_b31_10 T_b31) = true := by decide +kernel
theorem bx_b31_10 {l Y x w1 w2 : ℝ} (M : MsgOk T_b31.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b31_10.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b31_10.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b31 l Y x w1 w2 :=
  int_sound ok_b31_10 w0_b31_10 w1_b31_10 w2_b31_10 w3_b31_10 k0_b31_10 k1_b31_10 k2_b31_10 k3_b31_10 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b31_11 : Iv := ⟨(13/128), (7/64), (18997/100000), (24257/100000), (21663/100000), (228709/100000), (110649/50000), (224933/100000), (27/256)⟩
theorem ok_b31_11 : okI P2 I_b31_11 = true := by decide +kernel
theorem w0_b31_11 : (iP1 P2 I_b31_11 T_b31).wf = true := by decide +kernel
theorem k0_b31_11 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_b31_11 T_b31) = true := by decide +kernel
theorem w1_b31_11 : (iP2 P2 I_b31_11 T_b31).wf = true := by decide +kernel
theorem k1_b31_11 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP2 P2 I_b31_11 T_b31) = true := by decide +kernel
theorem w2_b31_11 : (iP3 P2 I_b31_11 T_b31).wf = true := by decide +kernel
theorem k2_b31_11 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP3 P2 I_b31_11 T_b31) = true := by decide +kernel
theorem w3_b31_11 : (iP4 P2 I_b31_11 T_b31).wf = true := by decide +kernel
theorem k3_b31_11 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP4 P2 I_b31_11 T_b31) = true := by decide +kernel
theorem bx_b31_11 {l Y x w1 w2 : ℝ} (M : MsgOk T_b31.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b31_11.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b31_11.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b31 l Y x w1 w2 :=
  int_sound ok_b31_11 w0_b31_11 w1_b31_11 w2_b31_11 w3_b31_11 k0_b31_11 k1_b31_11 k2_b31_11 k3_b31_11 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b31_12 : Iv := ⟨(7/64), (1/8), (16219/100000), (716/3125), (19623/100000), (110649/50000), (41589/20000), (214397/100000), (15/128)⟩
theorem ok_b31_12 : okI P1 I_b31_12 = true := by decide +kernel
theorem w0_b31_12 : (iP1 P1 I_b31_12 T_b31).wf = true := by decide +kernel
theorem k0_b31_12 : check (.cut 2 .leaf .leaf) (iP1 P1 I_b31_12 T_b31) = true := by decide +kernel
theorem w1_b31_12 : (iP2 P1 I_b31_12 T_b31).wf = true := by decide +kernel
theorem k1_b31_12 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P1 I_b31_12 T_b31) = true := by decide +kernel
theorem w2_b31_12 : (iP3 P1 I_b31_12 T_b31).wf = true := by decide +kernel
theorem k2_b31_12 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P1 I_b31_12 T_b31) = true := by decide +kernel
theorem w3_b31_12 : (iP4 P1 I_b31_12 T_b31).wf = true := by decide +kernel
theorem k3_b31_12 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P1 I_b31_12 T_b31) = true := by decide +kernel
theorem bx_b31_12 {l Y x w1 w2 : ℝ} (M : MsgOk T_b31.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b31_12.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b31_12.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b31 l Y x w1 w2 :=
  int_sound ok_b31_12 w0_b31_12 w1_b31_12 w2_b31_12 w3_b31_12 k0_b31_12 k1_b31_12 k2_b31_12 k3_b31_12 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b31_13 : Iv := ⟨(7/64), (15/128), (20319/100000), (3223/12500), (2309/10000), (110649/50000), (214399/100000), (217787/100000), (29/256)⟩
theorem ok_b31_13 : okI P2 I_b31_13 = true := by decide +kernel
theorem w0_b31_13 : (iP1 P2 I_b31_13 T_b31).wf = true := by decide +kernel
theorem k0_b31_13 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_b31_13 T_b31) = true := by decide +kernel
theorem w1_b31_13 : (iP2 P2 I_b31_13 T_b31).wf = true := by decide +kernel
theorem k1_b31_13 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP2 P2 I_b31_13 T_b31) = true := by decide +kernel
theorem w2_b31_13 : (iP3 P2 I_b31_13 T_b31).wf = true := by decide +kernel
theorem k2_b31_13 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P2 I_b31_13 T_b31) = true := by decide +kernel
theorem w3_b31_13 : (iP4 P2 I_b31_13 T_b31).wf = true := by decide +kernel
theorem k3_b31_13 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP4 P2 I_b31_13 T_b31) = true := by decide +kernel
theorem bx_b31_13 {l Y x w1 w2 : ℝ} (M : MsgOk T_b31.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b31_13.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b31_13.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b31 l Y x w1 w2 :=
  int_sound ok_b31_13 w0_b31_13 w1_b31_13 w2_b31_13 w3_b31_13 k0_b31_13 k1_b31_13 k2_b31_13 k3_b31_13 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b31_14 : Iv := ⟨(15/128), (1/8), (2703/12500), (3411/12500), (24497/100000), (214399/100000), (41589/20000), (105559/50000), (31/256)⟩
theorem ok_b31_14 : okI P2 I_b31_14 = true := by decide +kernel
theorem w0_b31_14 : (iP1 P2 I_b31_14 T_b31).wf = true := by decide +kernel
theorem k0_b31_14 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_b31_14 T_b31) = true := by decide +kernel
theorem w1_b31_14 : (iP2 P2 I_b31_14 T_b31).wf = true := by decide +kernel
theorem k1_b31_14 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P2 I_b31_14 T_b31) = true := by decide +kernel
theorem w2_b31_14 : (iP3 P2 I_b31_14 T_b31).wf = true := by decide +kernel
theorem k2_b31_14 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P2 I_b31_14 T_b31) = true := by decide +kernel
theorem w3_b31_14 : (iP4 P2 I_b31_14 T_b31).wf = true := by decide +kernel
theorem k3_b31_14 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP4 P2 I_b31_14 T_b31) = true := by decide +kernel
theorem bx_b31_14 {l Y x w1 w2 : ℝ} (M : MsgOk T_b31.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b31_14.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b31_14.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b31 l Y x w1 w2 :=
  int_sound ok_b31_14 w0_b31_14 w1_b31_14 w2_b31_14 w3_b31_14 k0_b31_14 k1_b31_14 k2_b31_14 k3_b31_14 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b31_15 : Iv := ⟨(1/8), (9/64), (573/3125), (25439/100000), (686/3125), (41589/20000), (196167/100000), (201881/100000), (17/128)⟩
theorem ok_b31_15 : okI P1 I_b31_15 = true := by decide +kernel
theorem w0_b31_15 : (iP1 P1 I_b31_15 T_b31).wf = true := by decide +kernel
theorem k0_b31_15 : check (.cut 2 .leaf .leaf) (iP1 P1 I_b31_15 T_b31) = true := by decide +kernel
theorem w1_b31_15 : (iP2 P1 I_b31_15 T_b31).wf = true := by decide +kernel
theorem k1_b31_15 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P1 I_b31_15 T_b31) = true := by decide +kernel
theorem w2_b31_15 : (iP3 P1 I_b31_15 T_b31).wf = true := by decide +kernel
theorem k2_b31_15 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P1 I_b31_15 T_b31) = true := by decide +kernel
theorem w3_b31_15 : (iP4 P1 I_b31_15 T_b31).wf = true := by decide +kernel
theorem k3_b31_15 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf (.cut 1 .leaf .leaf)) .leaf)) .leaf) (iP4 P1 I_b31_15 T_b31) = true := by decide +kernel
theorem bx_b31_15 {l Y x w1 w2 : ℝ} (M : MsgOk T_b31.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b31_15.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b31_15.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b31 l Y x w1 w2 :=
  int_sound ok_b31_15 w0_b31_15 w1_b31_15 w2_b31_15 w3_b31_15 k0_b31_15 k1_b31_15 k2_b31_15 k3_b31_15 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b31_16 : Iv := ⟨(9/64), (5/32), (2551/12500), (872/3125), (6057/25000), (196167/100000), (18563/10000), (95379/50000), (19/128)⟩
theorem ok_b31_16 : okI P1 I_b31_16 = true := by decide +kernel
theorem w0_b31_16 : (iP1 P1 I_b31_16 T_b31).wf = true := by decide +kernel
theorem k0_b31_16 : check (.cut 2 .leaf .leaf) (iP1 P1 I_b31_16 T_b31) = true := by decide +kernel
theorem w1_b31_16 : (iP2 P1 I_b31_16 T_b31).wf = true := by decide +kernel
theorem k1_b31_16 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP2 P1 I_b31_16 T_b31) = true := by decide +kernel
theorem w2_b31_16 : (iP3 P1 I_b31_16 T_b31).wf = true := by decide +kernel
theorem k2_b31_16 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P1 I_b31_16 T_b31) = true := by decide +kernel
theorem w3_b31_16 : (iP4 P1 I_b31_16 T_b31).wf = true := by decide +kernel
theorem k3_b31_16 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP4 P1 I_b31_16 T_b31) = true := by decide +kernel
theorem bx_b31_16 {l Y x w1 w2 : ℝ} (M : MsgOk T_b31.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b31_16.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b31_16.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b31.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b31 l Y x w1 w2 :=
  int_sound ok_b31_16 w0_b31_16 w1_b31_16 w2_b31_16 w3_b31_16 k0_b31_16 k1_b31_16 k2_b31_16 k3_b31_16 M lo hi Y0 he0 he1 x0 x1 hr hw
end FPL.Disp.Mixed.Window
