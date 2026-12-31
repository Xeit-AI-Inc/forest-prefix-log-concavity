import FPL.Disp.Mixed.Data

/-!
# 5.6(b) (computation) on [1.61, 2.51], part 028

Kernel checks of cells of the certificate of `FPL/Disp/Mixed/Window.lean`: on each cell four polynomials are positive.

S is claimed, not established.
-/

namespace FPL.Disp.Mixed.Window
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
def I_b33_9 : Iv := ⟨(13/128), (7/64), (18997/100000), (24257/100000), (21663/100000), (228709/100000), (110649/50000), (224933/100000), (27/256)⟩
theorem ok_b33_9 : okI P2 I_b33_9 = true := by decide +kernel
theorem w0_b33_9 : (iP1 P2 I_b33_9 T_b33).wf = true := by decide +kernel
theorem k0_b33_9 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_b33_9 T_b33) = true := by decide +kernel
theorem w1_b33_9 : (iP2 P2 I_b33_9 T_b33).wf = true := by decide +kernel
theorem k1_b33_9 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP2 P2 I_b33_9 T_b33) = true := by decide +kernel
theorem w2_b33_9 : (iP3 P2 I_b33_9 T_b33).wf = true := by decide +kernel
theorem k2_b33_9 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P2 I_b33_9 T_b33) = true := by decide +kernel
theorem w3_b33_9 : (iP4 P2 I_b33_9 T_b33).wf = true := by decide +kernel
theorem k3_b33_9 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP4 P2 I_b33_9 T_b33) = true := by decide +kernel
theorem bx_b33_9 {l Y x w1 w2 : ℝ} (M : MsgOk T_b33.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b33_9.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b33_9.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b33.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b33 l Y x w1 w2 :=
  int_sound ok_b33_9 w0_b33_9 w1_b33_9 w2_b33_9 w3_b33_9 k0_b33_9 k1_b33_9 k2_b33_9 k3_b33_9 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b33_10 : Iv := ⟨(7/64), (1/8), (16219/100000), (716/3125), (19623/100000), (110649/50000), (41589/20000), (214397/100000), (15/128)⟩
theorem ok_b33_10 : okI P1 I_b33_10 = true := by decide +kernel
theorem w0_b33_10 : (iP1 P1 I_b33_10 T_b33).wf = true := by decide +kernel
theorem k0_b33_10 : check (.cut 2 .leaf .leaf) (iP1 P1 I_b33_10 T_b33) = true := by decide +kernel
theorem w1_b33_10 : (iP2 P1 I_b33_10 T_b33).wf = true := by decide +kernel
theorem k1_b33_10 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P1 I_b33_10 T_b33) = true := by decide +kernel
theorem w2_b33_10 : (iP3 P1 I_b33_10 T_b33).wf = true := by decide +kernel
theorem k2_b33_10 : check (.cut 2 .leaf .leaf) (iP3 P1 I_b33_10 T_b33) = true := by decide +kernel
theorem w3_b33_10 : (iP4 P1 I_b33_10 T_b33).wf = true := by decide +kernel
theorem k3_b33_10 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P1 I_b33_10 T_b33) = true := by decide +kernel
theorem bx_b33_10 {l Y x w1 w2 : ℝ} (M : MsgOk T_b33.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b33_10.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b33_10.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b33.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b33 l Y x w1 w2 :=
  int_sound ok_b33_10 w0_b33_10 w1_b33_10 w2_b33_10 w3_b33_10 k0_b33_10 k1_b33_10 k2_b33_10 k3_b33_10 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b33_11 : Iv := ⟨(7/64), (15/128), (20319/100000), (3223/12500), (2309/10000), (110649/50000), (214399/100000), (217787/100000), (29/256)⟩
theorem ok_b33_11 : okI P2 I_b33_11 = true := by decide +kernel
theorem w0_b33_11 : (iP1 P2 I_b33_11 T_b33).wf = true := by decide +kernel
theorem k0_b33_11 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_b33_11 T_b33) = true := by decide +kernel
theorem w1_b33_11 : (iP2 P2 I_b33_11 T_b33).wf = true := by decide +kernel
theorem k1_b33_11 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP2 P2 I_b33_11 T_b33) = true := by decide +kernel
theorem w2_b33_11 : (iP3 P2 I_b33_11 T_b33).wf = true := by decide +kernel
theorem k2_b33_11 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P2 I_b33_11 T_b33) = true := by decide +kernel
theorem w3_b33_11 : (iP4 P2 I_b33_11 T_b33).wf = true := by decide +kernel
theorem k3_b33_11 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP4 P2 I_b33_11 T_b33) = true := by decide +kernel
theorem bx_b33_11 {l Y x w1 w2 : ℝ} (M : MsgOk T_b33.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b33_11.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b33_11.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b33.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b33 l Y x w1 w2 :=
  int_sound ok_b33_11 w0_b33_11 w1_b33_11 w2_b33_11 w3_b33_11 k0_b33_11 k1_b33_11 k2_b33_11 k3_b33_11 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b33_12 : Iv := ⟨(15/128), (1/8), (2703/12500), (3411/12500), (24497/100000), (214399/100000), (41589/20000), (105559/50000), (31/256)⟩
theorem ok_b33_12 : okI P2 I_b33_12 = true := by decide +kernel
theorem w0_b33_12 : (iP1 P2 I_b33_12 T_b33).wf = true := by decide +kernel
theorem k0_b33_12 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_b33_12 T_b33) = true := by decide +kernel
theorem w1_b33_12 : (iP2 P2 I_b33_12 T_b33).wf = true := by decide +kernel
theorem k1_b33_12 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P2 I_b33_12 T_b33) = true := by decide +kernel
theorem w2_b33_12 : (iP3 P2 I_b33_12 T_b33).wf = true := by decide +kernel
theorem k2_b33_12 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P2 I_b33_12 T_b33) = true := by decide +kernel
theorem w3_b33_12 : (iP4 P2 I_b33_12 T_b33).wf = true := by decide +kernel
theorem k3_b33_12 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP4 P2 I_b33_12 T_b33) = true := by decide +kernel
theorem bx_b33_12 {l Y x w1 w2 : ℝ} (M : MsgOk T_b33.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b33_12.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b33_12.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b33.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b33 l Y x w1 w2 :=
  int_sound ok_b33_12 w0_b33_12 w1_b33_12 w2_b33_12 w3_b33_12 k0_b33_12 k1_b33_12 k2_b33_12 k3_b33_12 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b33_13 : Iv := ⟨(1/8), (9/64), (573/3125), (25439/100000), (686/3125), (41589/20000), (196167/100000), (201881/100000), (17/128)⟩
theorem ok_b33_13 : okI P1 I_b33_13 = true := by decide +kernel
theorem w0_b33_13 : (iP1 P1 I_b33_13 T_b33).wf = true := by decide +kernel
theorem k0_b33_13 : check (.cut 2 .leaf .leaf) (iP1 P1 I_b33_13 T_b33) = true := by decide +kernel
theorem w1_b33_13 : (iP2 P1 I_b33_13 T_b33).wf = true := by decide +kernel
theorem k1_b33_13 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P1 I_b33_13 T_b33) = true := by decide +kernel
theorem w2_b33_13 : (iP3 P1 I_b33_13 T_b33).wf = true := by decide +kernel
theorem k2_b33_13 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P1 I_b33_13 T_b33) = true := by decide +kernel
theorem w3_b33_13 : (iP4 P1 I_b33_13 T_b33).wf = true := by decide +kernel
theorem k3_b33_13 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP4 P1 I_b33_13 T_b33) = true := by decide +kernel
theorem bx_b33_13 {l Y x w1 w2 : ℝ} (M : MsgOk T_b33.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b33_13.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b33_13.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b33.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b33 l Y x w1 w2 :=
  int_sound ok_b33_13 w0_b33_13 w1_b33_13 w2_b33_13 w3_b33_13 k0_b33_13 k1_b33_13 k2_b33_13 k3_b33_13 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b33_14 : Iv := ⟨(9/64), (5/32), (2551/12500), (872/3125), (6057/25000), (196167/100000), (18563/10000), (95379/50000), (19/128)⟩
theorem ok_b33_14 : okI P1 I_b33_14 = true := by decide +kernel
theorem w0_b33_14 : (iP1 P1 I_b33_14 T_b33).wf = true := by decide +kernel
theorem k0_b33_14 : check (.cut 2 .leaf .leaf) (iP1 P1 I_b33_14 T_b33) = true := by decide +kernel
theorem w1_b33_14 : (iP2 P1 I_b33_14 T_b33).wf = true := by decide +kernel
theorem k1_b33_14 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP2 P1 I_b33_14 T_b33) = true := by decide +kernel
theorem w2_b33_14 : (iP3 P1 I_b33_14 T_b33).wf = true := by decide +kernel
theorem k2_b33_14 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P1 I_b33_14 T_b33) = true := by decide +kernel
theorem w3_b33_14 : (iP4 P1 I_b33_14 T_b33).wf = true := by decide +kernel
theorem k3_b33_14 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP4 P1 I_b33_14 T_b33) = true := by decide +kernel
theorem bx_b33_14 {l Y x w1 w2 : ℝ} (M : MsgOk T_b33.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b33_14.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b33_14.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b33.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b33 l Y x w1 w2 :=
  int_sound ok_b33_14 w0_b33_14 w1_b33_14 w2_b33_14 w3_b33_14 k0_b33_14 k1_b33_14 k2_b33_14 k3_b33_14 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b33_15 : Iv := ⟨(1/8), (9/64), (716/3125), (30229/100000), (26639/100000), (41589/20000), (196167/100000), (201881/100000), (17/128)⟩
theorem ok_b33_15 : okI P2 I_b33_15 = true := by decide +kernel
theorem w0_b33_15 : (iP1 P2 I_b33_15 T_b33).wf = true := by decide +kernel
theorem k0_b33_15 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_b33_15 T_b33) = true := by decide +kernel
theorem w1_b33_15 : (iP2 P2 I_b33_15 T_b33).wf = true := by decide +kernel
theorem k1_b33_15 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P2 I_b33_15 T_b33) = true := by decide +kernel
theorem w2_b33_15 : (iP3 P2 I_b33_15 T_b33).wf = true := by decide +kernel
theorem k2_b33_15 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P2 I_b33_15 T_b33) = true := by decide +kernel
theorem w3_b33_15 : (iP4 P2 I_b33_15 T_b33).wf = true := by decide +kernel
theorem k3_b33_15 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP4 P2 I_b33_15 T_b33) = true := by decide +kernel
theorem bx_b33_15 {l Y x w1 w2 : ℝ} (M : MsgOk T_b33.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b33_15.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b33_15.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b33.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b33 l Y x w1 w2 :=
  int_sound ok_b33_15 w0_b33_15 w1_b33_15 w2_b33_15 w3_b33_15 k0_b33_15 k1_b33_15 k2_b33_15 k3_b33_15 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b33_16 : Iv := ⟨(9/64), (5/32), (25439/100000), (33087/100000), (14669/50000), (196167/100000), (18563/10000), (95379/50000), (19/128)⟩
theorem ok_b33_16 : okI P2 I_b33_16 = true := by decide +kernel
theorem w0_b33_16 : (iP1 P2 I_b33_16 T_b33).wf = true := by decide +kernel
theorem k0_b33_16 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_b33_16 T_b33) = true := by decide +kernel
theorem w1_b33_16 : (iP2 P2 I_b33_16 T_b33).wf = true := by decide +kernel
theorem k1_b33_16 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_b33_16 T_b33) = true := by decide +kernel
theorem w2_b33_16 : (iP3 P2 I_b33_16 T_b33).wf = true := by decide +kernel
theorem k2_b33_16 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P2 I_b33_16 T_b33) = true := by decide +kernel
theorem w3_b33_16 : (iP4 P2 I_b33_16 T_b33).wf = true := by decide +kernel
theorem k3_b33_16 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P2 I_b33_16 T_b33) = true := by decide +kernel
theorem bx_b33_16 {l Y x w1 w2 : ℝ} (M : MsgOk T_b33.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b33_16.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b33_16.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b33.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b33 l Y x w1 w2 :=
  int_sound ok_b33_16 w0_b33_16 w1_b33_16 w2_b33_16 w3_b33_16 k0_b33_16 k1_b33_16 k2_b33_16 k3_b33_16 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b33_17 : Iv := ⟨(5/32), (3/16), (22439/100000), (1633/5000), (27681/100000), (18563/10000), (83699/50000), (88049/50000), (11/64)⟩
theorem ok_b33_17 : okI P1 I_b33_17 = true := by decide +kernel
theorem w0_b33_17 : (iP1 P1 I_b33_17 T_b33).wf = true := by decide +kernel
theorem k0_b33_17 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P1 I_b33_17 T_b33) = true := by decide +kernel
theorem w1_b33_17 : (iP2 P1 I_b33_17 T_b33).wf = true := by decide +kernel
theorem k1_b33_17 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P1 I_b33_17 T_b33) = true := by decide +kernel
theorem w2_b33_17 : (iP3 P1 I_b33_17 T_b33).wf = true := by decide +kernel
theorem k2_b33_17 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P1 I_b33_17 T_b33) = true := by decide +kernel
theorem w3_b33_17 : (iP4 P1 I_b33_17 T_b33).wf = true := by decide +kernel
theorem k3_b33_17 : check (.cut 2 (.cut 2 .leaf (.cut 1 .leaf .leaf)) .leaf) (iP4 P1 I_b33_17 T_b33) = true := by decide +kernel
theorem bx_b33_17 {l Y x w1 w2 : ℝ} (M : MsgOk T_b33.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b33_17.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b33_17.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b33.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b33 l Y x w1 w2 :=
  int_sound ok_b33_17 w0_b33_17 w1_b33_17 w2_b33_17 w3_b33_17 k0_b33_17 k1_b33_17 k2_b33_17 k3_b33_17 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b33_18 : Iv := ⟨(5/32), (3/16), (872/3125), (4821/12500), (1669/5000), (18563/10000), (83699/50000), (88049/50000), (11/64)⟩
theorem ok_b33_18 : okI P2 I_b33_18 = true := by decide +kernel
theorem w0_b33_18 : (iP1 P2 I_b33_18 T_b33).wf = true := by decide +kernel
theorem k0_b33_18 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_b33_18 T_b33) = true := by decide +kernel
theorem w1_b33_18 : (iP2 P2 I_b33_18 T_b33).wf = true := by decide +kernel
theorem k1_b33_18 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_b33_18 T_b33) = true := by decide +kernel
theorem w2_b33_18 : (iP3 P2 I_b33_18 T_b33).wf = true := by decide +kernel
theorem k2_b33_18 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P2 I_b33_18 T_b33) = true := by decide +kernel
theorem w3_b33_18 : (iP4 P2 I_b33_18 T_b33).wf = true := by decide +kernel
theorem k3_b33_18 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P2 I_b33_18 T_b33) = true := by decide +kernel
theorem bx_b33_18 {l Y x w1 w2 : ℝ} (M : MsgOk T_b33.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b33_18.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b33_18.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b33.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b33 l Y x w1 w2 :=
  int_sound ok_b33_18 w0_b33_18 w1_b33_18 w2_b33_18 w3_b33_18 k0_b33_18 k1_b33_18 k2_b33_18 k3_b33_18 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b33_19 : Iv := ⟨(3/16), (1/4), (1319/5000), (41541/100000), (34249/100000), (83699/50000), (13863/10000), (75991/50000), (7/32)⟩
theorem ok_b33_19 : okI P1 I_b33_19 = true := by decide +kernel
theorem w0_b33_19 : (iP1 P1 I_b33_19 T_b33).wf = true := by decide +kernel
theorem k0_b33_19 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P1 I_b33_19 T_b33) = true := by decide +kernel
theorem w1_b33_19 : (iP2 P1 I_b33_19 T_b33).wf = true := by decide +kernel
theorem k1_b33_19 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P1 I_b33_19 T_b33) = true := by decide +kernel
theorem w2_b33_19 : (iP3 P1 I_b33_19 T_b33).wf = true := by decide +kernel
theorem k2_b33_19 : check (.cut 2 .leaf .leaf) (iP3 P1 I_b33_19 T_b33) = true := by decide +kernel
theorem w3_b33_19 : (iP4 P1 I_b33_19 T_b33).wf = true := by decide +kernel
theorem k3_b33_19 : check (.cut 2 .leaf .leaf) (iP4 P1 I_b33_19 T_b33) = true := by decide +kernel
theorem bx_b33_19 {l Y x w1 w2 : ℝ} (M : MsgOk T_b33.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b33_19.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b33_19.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b33.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b33 l Y x w1 w2 :=
  int_sound ok_b33_19 w0_b33_19 w1_b33_19 w2_b33_19 w3_b33_19 k0_b33_19 k1_b33_19 k2_b33_19 k3_b33_19 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b33_20 : Iv := ⟨(3/16), (7/32), (1633/5000), (10941/25000), (38367/100000), (83699/50000), (151983/100000), (159393/100000), (13/64)⟩
theorem ok_b33_20 : okI P2 I_b33_20 = true := by decide +kernel
theorem w0_b33_20 : (iP1 P2 I_b33_20 T_b33).wf = true := by decide +kernel
theorem k0_b33_20 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_b33_20 T_b33) = true := by decide +kernel
theorem w1_b33_20 : (iP2 P2 I_b33_20 T_b33).wf = true := by decide +kernel
theorem k1_b33_20 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_b33_20 T_b33) = true := by decide +kernel
theorem w2_b33_20 : (iP3 P2 I_b33_20 T_b33).wf = true := by decide +kernel
theorem k2_b33_20 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P2 I_b33_20 T_b33) = true := by decide +kernel
theorem w3_b33_20 : (iP4 P2 I_b33_20 T_b33).wf = true := by decide +kernel
theorem k3_b33_20 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P2 I_b33_20 T_b33) = true := by decide +kernel
theorem bx_b33_20 {l Y x w1 w2 : ℝ} (M : MsgOk T_b33.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b33_20.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b33_20.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b33.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b33 l Y x w1 w2 :=
  int_sound ok_b33_20 w0_b33_20 w1_b33_20 w2_b33_20 w3_b33_20 k0_b33_20 k1_b33_20 k2_b33_20 k3_b33_20 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b33_21 : Iv := ⟨(7/32), (1/4), (37199/100000), (1522/3125), (21559/50000), (151983/100000), (13863/10000), (145083/100000), (15/64)⟩
theorem ok_b33_21 : okI P2 I_b33_21 = true := by decide +kernel
theorem w0_b33_21 : (iP1 P2 I_b33_21 T_b33).wf = true := by decide +kernel
theorem k0_b33_21 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_b33_21 T_b33) = true := by decide +kernel
theorem w1_b33_21 : (iP2 P2 I_b33_21 T_b33).wf = true := by decide +kernel
theorem k1_b33_21 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_b33_21 T_b33) = true := by decide +kernel
theorem w2_b33_21 : (iP3 P2 I_b33_21 T_b33).wf = true := by decide +kernel
theorem k2_b33_21 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P2 I_b33_21 T_b33) = true := by decide +kernel
theorem w3_b33_21 : (iP4 P2 I_b33_21 T_b33).wf = true := by decide +kernel
theorem k3_b33_21 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P2 I_b33_21 T_b33) = true := by decide +kernel
theorem bx_b33_21 {l Y x w1 w2 : ℝ} (M : MsgOk T_b33.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b33_21.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b33_21.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b33.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b33 l Y x w1 w2 :=
  int_sound ok_b33_21 w0_b33_21 w1_b33_21 w2_b33_21 w3_b33_21 k0_b33_21 k1_b33_21 k2_b33_21 k3_b33_21 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b33_22 : Iv := ⟨(1/4), (3/8), (1353/4000), (28619/50000), (46217/100000), (13863/10000), (24521/25000), (58157/50000), (5/16)⟩
theorem ok_b33_22 : okI P1 I_b33_22 = true := by decide +kernel
theorem w0_b33_22 : (iP1 P1 I_b33_22 T_b33).wf = true := by decide +kernel
theorem k0_b33_22 : check (.cut 2 .leaf .leaf) (iP1 P1 I_b33_22 T_b33) = true := by decide +kernel
theorem w1_b33_22 : (iP2 P1 I_b33_22 T_b33).wf = true := by decide +kernel
theorem k1_b33_22 : check (.cut 2 .leaf .leaf) (iP2 P1 I_b33_22 T_b33) = true := by decide +kernel
theorem w2_b33_22 : (iP3 P1 I_b33_22 T_b33).wf = true := by decide +kernel
theorem k2_b33_22 : check (.cut 2 .leaf .leaf) (iP3 P1 I_b33_22 T_b33) = true := by decide +kernel
theorem w3_b33_22 : (iP4 P1 I_b33_22 T_b33).wf = true := by decide +kernel
theorem k3_b33_22 : check (.cut 2 .leaf .leaf) (iP4 P1 I_b33_22 T_b33) = true := by decide +kernel
theorem bx_b33_22 {l Y x w1 w2 : ℝ} (M : MsgOk T_b33.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b33_22.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b33_22.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b33.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b33 l Y x w1 w2 :=
  int_sound ok_b33_22 w0_b33_22 w1_b33_22 w2_b33_22 w3_b33_22 k0_b33_22 k1_b33_22 k2_b33_22 k3_b33_22 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b33_23 : Iv := ⟨(1/4), (3/8), (41541/100000), (66333/100000), (3419/6250), (13863/10000), (24521/25000), (58157/50000), (5/16)⟩
theorem ok_b33_23 : okI P2 I_b33_23 = true := by decide +kernel
theorem w0_b33_23 : (iP1 P2 I_b33_23 T_b33).wf = true := by decide +kernel
theorem k0_b33_23 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_b33_23 T_b33) = true := by decide +kernel
theorem w1_b33_23 : (iP2 P2 I_b33_23 T_b33).wf = true := by decide +kernel
theorem k1_b33_23 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP2 P2 I_b33_23 T_b33) = true := by decide +kernel
theorem w2_b33_23 : (iP3 P2 I_b33_23 T_b33).wf = true := by decide +kernel
theorem k2_b33_23 : check (.cut 2 .leaf .leaf) (iP3 P2 I_b33_23 T_b33) = true := by decide +kernel
theorem w3_b33_23 : (iP4 P2 I_b33_23 T_b33).wf = true := by decide +kernel
theorem k3_b33_23 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP4 P2 I_b33_23 T_b33) = true := by decide +kernel
theorem bx_b33_23 {l Y x w1 w2 : ℝ} (M : MsgOk T_b33.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b33_23.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b33_23.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b33.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b33 l Y x w1 w2 :=
  int_sound ok_b33_23 w0_b33_23 w1_b33_23 w2_b33_23 w3_b33_23 k0_b33_23 k1_b33_23 k2_b33_23 k3_b33_23 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b33_24 : Iv := ⟨(3/8), (1/2), (23617/50000), (40657/50000), (1643/2500), (24521/25000), (13863/20000), (82667/100000), (7/16)⟩
theorem ok_b33_24 : okI P0 I_b33_24 = true := by decide +kernel
theorem w0_b33_24 : (iP1 P0 I_b33_24 T_b33).wf = true := by decide +kernel
theorem k0_b33_24 : check (.cut 2 .leaf .leaf) (iP1 P0 I_b33_24 T_b33) = true := by decide +kernel
theorem w1_b33_24 : (iP2 P0 I_b33_24 T_b33).wf = true := by decide +kernel
theorem k1_b33_24 : check (.cut 2 .leaf .leaf) (iP2 P0 I_b33_24 T_b33) = true := by decide +kernel
theorem w2_b33_24 : (iP3 P0 I_b33_24 T_b33).wf = true := by decide +kernel
theorem k2_b33_24 : check (.cut 2 .leaf .leaf) (iP3 P0 I_b33_24 T_b33) = true := by decide +kernel
theorem w3_b33_24 : (iP4 P0 I_b33_24 T_b33).wf = true := by decide +kernel
theorem k3_b33_24 : check (.cut 2 .leaf .leaf) (iP4 P0 I_b33_24 T_b33) = true := by decide +kernel
theorem bx_b33_24 {l Y x w1 w2 : ℝ} (M : MsgOk T_b33.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b33_24.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b33_24.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b33.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b33 l Y x w1 w2 :=
  int_sound ok_b33_24 w0_b33_24 w1_b33_24 w2_b33_24 w3_b33_24 k0_b33_24 k1_b33_24 k2_b33_24 k3_b33_24 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b33_25 : Iv := ⟨(1/2), (5/8), (11811/20000), (94341/100000), (9781/12500), (13863/20000), (47001/100000), (1798/3125), (9/16)⟩
theorem ok_b33_25 : okI P0 I_b33_25 = true := by decide +kernel
theorem w0_b33_25 : (iP1 P0 I_b33_25 T_b33).wf = true := by decide +kernel
theorem k0_b33_25 : check .leaf (iP1 P0 I_b33_25 T_b33) = true := by decide +kernel
theorem w1_b33_25 : (iP2 P0 I_b33_25 T_b33).wf = true := by decide +kernel
theorem k1_b33_25 : check .leaf (iP2 P0 I_b33_25 T_b33) = true := by decide +kernel
theorem w2_b33_25 : (iP3 P0 I_b33_25 T_b33).wf = true := by decide +kernel
theorem k2_b33_25 : check .leaf (iP3 P0 I_b33_25 T_b33) = true := by decide +kernel
theorem w3_b33_25 : (iP4 P0 I_b33_25 T_b33).wf = true := by decide +kernel
theorem k3_b33_25 : check .leaf (iP4 P0 I_b33_25 T_b33) = true := by decide +kernel
theorem bx_b33_25 {l Y x w1 w2 : ℝ} (M : MsgOk T_b33.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b33_25.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b33_25.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b33.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b33 l Y x w1 w2 :=
  int_sound ok_b33_25 w0_b33_25 w1_b33_25 w2_b33_25 w3_b33_25 k0_b33_25 k1_b33_25 k2_b33_25 k3_b33_25 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b33_26 : Iv := ⟨(5/8), (3/4), (34813/50000), (21173/20000), (4469/5000), (47001/100000), (28769/100000), (37469/100000), (11/16)⟩
theorem ok_b33_26 : okI P0 I_b33_26 = true := by decide +kernel
theorem w0_b33_26 : (iP1 P0 I_b33_26 T_b33).wf = true := by decide +kernel
theorem k0_b33_26 : check .leaf (iP1 P0 I_b33_26 T_b33) = true := by decide +kernel
theorem w1_b33_26 : (iP2 P0 I_b33_26 T_b33).wf = true := by decide +kernel
theorem k1_b33_26 : check .leaf (iP2 P0 I_b33_26 T_b33) = true := by decide +kernel
theorem w2_b33_26 : (iP3 P0 I_b33_26 T_b33).wf = true := by decide +kernel
theorem k2_b33_26 : check .leaf (iP3 P0 I_b33_26 T_b33) = true := by decide +kernel
theorem w3_b33_26 : (iP4 P0 I_b33_26 T_b33).wf = true := by decide +kernel
theorem k3_b33_26 : check .leaf (iP4 P0 I_b33_26 T_b33) = true := by decide +kernel
theorem bx_b33_26 {l Y x w1 w2 : ℝ} (M : MsgOk T_b33.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b33_26.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b33_26.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b33.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b33 l Y x w1 w2 :=
  int_sound ok_b33_26 w0_b33_26 w1_b33_26 w2_b33_26 w3_b33_26 k0_b33_26 k1_b33_26 k2_b33_26 k3_b33_26 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b33_27 : Iv := ⟨(3/4), (7/8), (15837/20000), (116197/100000), (19879/20000), (28769/100000), (6677/50000), (20763/100000), (13/16)⟩
theorem ok_b33_27 : okI P0 I_b33_27 = true := by decide +kernel
theorem w0_b33_27 : (iP1 P0 I_b33_27 T_b33).wf = true := by decide +kernel
theorem k0_b33_27 : check .leaf (iP1 P0 I_b33_27 T_b33) = true := by decide +kernel
theorem w1_b33_27 : (iP2 P0 I_b33_27 T_b33).wf = true := by decide +kernel
theorem k1_b33_27 : check .leaf (iP2 P0 I_b33_27 T_b33) = true := by decide +kernel
theorem w2_b33_27 : (iP3 P0 I_b33_27 T_b33).wf = true := by decide +kernel
theorem k2_b33_27 : check .leaf (iP3 P0 I_b33_27 T_b33) = true := by decide +kernel
theorem w3_b33_27 : (iP4 P0 I_b33_27 T_b33).wf = true := by decide +kernel
theorem k3_b33_27 : check .leaf (iP4 P0 I_b33_27 T_b33) = true := by decide +kernel
theorem bx_b33_27 {l Y x w1 w2 : ℝ} (M : MsgOk T_b33.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b33_27.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b33_27.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b33.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b33 l Y x w1 w2 :=
  int_sound ok_b33_27 w0_b33_27 w1_b33_27 w2_b33_27 w3_b33_27 k0_b33_27 k1_b33_27 k2_b33_27 k3_b33_27 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b33_28 : Iv := ⟨(7/8), (1), (8791/10000), (125561/100000), (108499/100000), (6677/50000), (0), (0), (1)⟩
theorem ok_b33_28 : okI P0 I_b33_28 = true := by decide +kernel
theorem w0_b33_28 : (iP1 P0 I_b33_28 T_b33).wf = true := by decide +kernel
theorem k0_b33_28 : check .leaf (iP1 P0 I_b33_28 T_b33) = true := by decide +kernel
theorem w1_b33_28 : (iP2 P0 I_b33_28 T_b33).wf = true := by decide +kernel
theorem k1_b33_28 : check .leaf (iP2 P0 I_b33_28 T_b33) = true := by decide +kernel
theorem w2_b33_28 : (iP3 P0 I_b33_28 T_b33).wf = true := by decide +kernel
theorem k2_b33_28 : check .leaf (iP3 P0 I_b33_28 T_b33) = true := by decide +kernel
theorem w3_b33_28 : (iP4 P0 I_b33_28 T_b33).wf = true := by decide +kernel
theorem k3_b33_28 : check .leaf (iP4 P0 I_b33_28 T_b33) = true := by decide +kernel
theorem bx_b33_28 {l Y x w1 w2 : ℝ} (M : MsgOk T_b33.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b33_28.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b33_28.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b33.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b33 l Y x w1 w2 :=
  int_sound ok_b33_28 w0_b33_28 w1_b33_28 w2_b33_28 w3_b33_28 k0_b33_28 k1_b33_28 k2_b33_28 k3_b33_28 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_0 : Iv := ⟨(0), (1/512), (0), (61/12500), (123/50000), (0), (623833/100000), (77979/12500), (1)⟩
theorem ok_c24_0 : okT P0 I_c24_0 = true := by decide +kernel
theorem w0_c24_0 : (tP1 P0 I_c24_0 T_c24).wf = true := by decide +kernel
theorem k0_c24_0 : check .leaf (tP1 P0 I_c24_0 T_c24) = true := by decide +kernel
theorem w1_c24_0 : (tP2 P0 I_c24_0 T_c24).wf = true := by decide +kernel
theorem k1_c24_0 : check .leaf (tP2 P0 I_c24_0 T_c24) = true := by decide +kernel
theorem w2_c24_0 : (tP3 P0 I_c24_0 T_c24).wf = true := by decide +kernel
theorem k2_c24_0 : check .leaf (tP3 P0 I_c24_0 T_c24) = true := by decide +kernel
theorem w3_c24_0 : (tP4 P0 I_c24_0 T_c24).wf = true := by decide +kernel
theorem k3_c24_0 : check .leaf (tP4 P0 I_c24_0 T_c24) = true := by decide +kernel
theorem bx_c24_0 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he1 : Real.exp (-Y) ≤ (I_c24_0.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  tail_sound ok_c24_0 w0_c24_0 w1_c24_0 w2_c24_0 w3_c24_0 k0_c24_0 k1_c24_0 k2_c24_0 k3_c24_0 M lo hi Y0 he1 x0 x1 hr
def I_c24_1 : Iv := ⟨(1/512), (1/256), (313/100000), (39/4000), (323/50000), (623833/100000), (277259/50000), (116657/20000), (3/1024)⟩
theorem ok_c24_1 : okI P0 I_c24_1 = true := by decide +kernel
theorem w0_c24_1 : (iP1 P0 I_c24_1 T_c24).wf = true := by decide +kernel
theorem k0_c24_1 : check .leaf (iP1 P0 I_c24_1 T_c24) = true := by decide +kernel
theorem w1_c24_1 : (iP2 P0 I_c24_1 T_c24).wf = true := by decide +kernel
theorem k1_c24_1 : check .leaf (iP2 P0 I_c24_1 T_c24) = true := by decide +kernel
theorem w2_c24_1 : (iP3 P0 I_c24_1 T_c24).wf = true := by decide +kernel
theorem k2_c24_1 : check .leaf (iP3 P0 I_c24_1 T_c24) = true := by decide +kernel
theorem w3_c24_1 : (iP4 P0 I_c24_1 T_c24).wf = true := by decide +kernel
theorem k3_c24_1 : check .leaf (iP4 P0 I_c24_1 T_c24) = true := by decide +kernel
theorem bx_c24_1 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_1.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_1.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_1 w0_c24_1 w1_c24_1 w2_c24_1 w3_c24_1 k0_c24_1 k1_c24_1 k2_c24_1 k3_c24_1 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_2 : Iv := ⟨(1/256), (1/128), (313/50000), (1941/100000), (1287/100000), (277259/50000), (121301/25000), (513971/100000), (3/512)⟩
theorem ok_c24_2 : okI P0 I_c24_2 = true := by decide +kernel
theorem w0_c24_2 : (iP1 P0 I_c24_2 T_c24).wf = true := by decide +kernel
theorem k0_c24_2 : check .leaf (iP1 P0 I_c24_2 T_c24) = true := by decide +kernel
theorem w1_c24_2 : (iP2 P0 I_c24_2 T_c24).wf = true := by decide +kernel
theorem k1_c24_2 : check .leaf (iP2 P0 I_c24_2 T_c24) = true := by decide +kernel
theorem w2_c24_2 : (iP3 P0 I_c24_2 T_c24).wf = true := by decide +kernel
theorem k2_c24_2 : check .leaf (iP3 P0 I_c24_2 T_c24) = true := by decide +kernel
theorem w3_c24_2 : (iP4 P0 I_c24_2 T_c24).wf = true := by decide +kernel
theorem k3_c24_2 : check .leaf (iP4 P0 I_c24_2 T_c24) = true := by decide +kernel
theorem bx_c24_2 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_2.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_2.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_2 w0_c24_2 w1_c24_2 w2_c24_2 w3_c24_2 k0_c24_2 k1_c24_2 k2_c24_2 k3_c24_2 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_3 : Iv := ⟨(1/128), (1/64), (1249/100000), (1923/50000), (1279/50000), (121301/25000), (415889/100000), (27791/6250), (3/256)⟩
theorem ok_c24_3 : okI P0 I_c24_3 = true := by decide +kernel
theorem w0_c24_3 : (iP1 P0 I_c24_3 T_c24).wf = true := by decide +kernel
theorem k0_c24_3 : check (.cut 2 .leaf .leaf) (iP1 P0 I_c24_3 T_c24) = true := by decide +kernel
theorem w1_c24_3 : (iP2 P0 I_c24_3 T_c24).wf = true := by decide +kernel
theorem k1_c24_3 : check .leaf (iP2 P0 I_c24_3 T_c24) = true := by decide +kernel
theorem w2_c24_3 : (iP3 P0 I_c24_3 T_c24).wf = true := by decide +kernel
theorem k2_c24_3 : check .leaf (iP3 P0 I_c24_3 T_c24) = true := by decide +kernel
theorem w3_c24_3 : (iP4 P0 I_c24_3 T_c24).wf = true := by decide +kernel
theorem k3_c24_3 : check .leaf (iP4 P0 I_c24_3 T_c24) = true := by decide +kernel
theorem bx_c24_3 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_3.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_3.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_3 w0_c24_3 w1_c24_3 w2_c24_3 w3_c24_3 k0_c24_3 k1_c24_3 k2_c24_3 k3_c24_3 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_4 : Iv := ⟨(1/64), (1/32), (621/25000), (7551/100000), (5051/100000), (415889/100000), (173287/50000), (375341/100000), (3/128)⟩
theorem ok_c24_4 : okI P0 I_c24_4 = true := by decide +kernel
theorem w0_c24_4 : (iP1 P0 I_c24_4 T_c24).wf = true := by decide +kernel
theorem k0_c24_4 : check (.cut 2 .leaf .leaf) (iP1 P0 I_c24_4 T_c24) = true := by decide +kernel
theorem w1_c24_4 : (iP2 P0 I_c24_4 T_c24).wf = true := by decide +kernel
theorem k1_c24_4 : check (.cut 2 .leaf .leaf) (iP2 P0 I_c24_4 T_c24) = true := by decide +kernel
theorem w2_c24_4 : (iP3 P0 I_c24_4 T_c24).wf = true := by decide +kernel
theorem k2_c24_4 : check (.cut 2 .leaf .leaf) (iP3 P0 I_c24_4 T_c24) = true := by decide +kernel
theorem w3_c24_4 : (iP4 P0 I_c24_4 T_c24).wf = true := by decide +kernel
theorem k3_c24_4 : check (.cut 2 .leaf .leaf) (iP4 P0 I_c24_4 T_c24) = true := by decide +kernel
theorem bx_c24_4 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_4.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_4.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_4 w0_c24_4 w1_c24_4 w2_c24_4 w3_c24_4 k0_c24_4 k1_c24_4 k2_c24_4 k3_c24_4 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_5 : Iv := ⟨(1/32), (1/16), (1227/25000), (3643/25000), (4929/50000), (173287/50000), (13863/5000), (153013/50000), (3/64)⟩
theorem ok_c24_5 : okI P0 I_c24_5 = true := by decide +kernel
theorem w0_c24_5 : (iP1 P0 I_c24_5 T_c24).wf = true := by decide +kernel
theorem k0_c24_5 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_c24_5 T_c24) = true := by decide +kernel
theorem w1_c24_5 : (iP2 P0 I_c24_5 T_c24).wf = true := by decide +kernel
theorem k1_c24_5 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P0 I_c24_5 T_c24) = true := by decide +kernel
theorem w2_c24_5 : (iP3 P0 I_c24_5 T_c24).wf = true := by decide +kernel
theorem k2_c24_5 : check (.cut 2 .leaf .leaf) (iP3 P0 I_c24_5 T_c24) = true := by decide +kernel
theorem w3_c24_5 : (iP4 P0 I_c24_5 T_c24).wf = true := by decide +kernel
theorem k3_c24_5 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P0 I_c24_5 T_c24) = true := by decide +kernel
theorem bx_c24_5 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_5.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_5.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_5 w0_c24_5 w1_c24_5 w2_c24_5 w3_c24_5 k0_c24_5 k1_c24_5 k2_c24_5 k3_c24_5 M lo hi Y0 he0 he1 x0 x1 hr hw
end FPL.Disp.Mixed.Window
