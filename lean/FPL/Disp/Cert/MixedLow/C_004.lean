import FPL.Disp.Mixed.LowData

/-!
# 5.6(b) (computation) on [1.21, 1.61], part 004

Kernel checks of cells of the certificate of `FPL/Disp/Mixed/Low.lean`: on each cell four polynomials are positive.

S is claimed, not established.
-/

namespace FPL.Disp.Mixed.Low
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
def I_b30_9 : Iv := ⟨(5/32), (3/16), (4329/25000), (1319/5000), (686/3125), (18563/10000), (83699/50000), (88049/50000), (11/64)⟩
theorem ok_b30_9 : okI P0 I_b30_9 = true := by decide +kernel
theorem w0_b30_9 : (iP1 P0 I_b30_9 T_b30).wf = true := by decide +kernel
theorem k0_b30_9 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_b30_9 T_b30) = true := by decide +kernel
theorem w1_b30_9 : (iP2 P0 I_b30_9 T_b30).wf = true := by decide +kernel
theorem k1_b30_9 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P0 I_b30_9 T_b30) = true := by decide +kernel
theorem w2_b30_9 : (iP3 P0 I_b30_9 T_b30).wf = true := by decide +kernel
theorem k2_b30_9 : check (.cut 2 .leaf .leaf) (iP3 P0 I_b30_9 T_b30) = true := by decide +kernel
theorem w3_b30_9 : (iP4 P0 I_b30_9 T_b30).wf = true := by decide +kernel
theorem k3_b30_9 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P0 I_b30_9 T_b30) = true := by decide +kernel
theorem bx_b30_9 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_9.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_9.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_9 w0_b30_9 w1_b30_9 w2_b30_9 w3_b30_9 k0_b30_9 k1_b30_9 k2_b30_9 k3_b30_9 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_10 : Iv := ⟨(3/16), (1/4), (10223/50000), (1353/4000), (27361/100000), (83699/50000), (13863/10000), (75991/50000), (7/32)⟩
theorem ok_b30_10 : okI P0 I_b30_10 = true := by decide +kernel
theorem w0_b30_10 : (iP1 P0 I_b30_10 T_b30).wf = true := by decide +kernel
theorem k0_b30_10 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_b30_10 T_b30) = true := by decide +kernel
theorem w1_b30_10 : (iP2 P0 I_b30_10 T_b30).wf = true := by decide +kernel
theorem k1_b30_10 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P0 I_b30_10 T_b30) = true := by decide +kernel
theorem w2_b30_10 : (iP3 P0 I_b30_10 T_b30).wf = true := by decide +kernel
theorem k2_b30_10 : check (.cut 2 .leaf .leaf) (iP3 P0 I_b30_10 T_b30) = true := by decide +kernel
theorem w3_b30_10 : (iP4 P0 I_b30_10 T_b30).wf = true := by decide +kernel
theorem k3_b30_10 : check (.cut 2 .leaf .leaf) (iP4 P0 I_b30_10 T_b30) = true := by decide +kernel
theorem bx_b30_10 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_10.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_10.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_10 w0_b30_10 w1_b30_10 w2_b30_10 w3_b30_10 k0_b30_10 k1_b30_10 k2_b30_10 k3_b30_10 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_11 : Iv := ⟨(1/4), (3/8), (6607/25000), (23617/50000), (9343/25000), (13863/10000), (24521/25000), (58157/50000), (5/16)⟩
theorem ok_b30_11 : okI P0 I_b30_11 = true := by decide +kernel
theorem w0_b30_11 : (iP1 P0 I_b30_11 T_b30).wf = true := by decide +kernel
theorem k0_b30_11 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_b30_11 T_b30) = true := by decide +kernel
theorem w1_b30_11 : (iP2 P0 I_b30_11 T_b30).wf = true := by decide +kernel
theorem k1_b30_11 : check (.cut 2 .leaf .leaf) (iP2 P0 I_b30_11 T_b30) = true := by decide +kernel
theorem w2_b30_11 : (iP3 P0 I_b30_11 T_b30).wf = true := by decide +kernel
theorem k2_b30_11 : check (.cut 2 .leaf .leaf) (iP3 P0 I_b30_11 T_b30) = true := by decide +kernel
theorem w3_b30_11 : (iP4 P0 I_b30_11 T_b30).wf = true := by decide +kernel
theorem k3_b30_11 : check (.cut 2 .leaf .leaf) (iP4 P0 I_b30_11 T_b30) = true := by decide +kernel
theorem bx_b30_11 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_11.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_11.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_11 w0_b30_11 w1_b30_11 w2_b30_11 w3_b30_11 k0_b30_11 k1_b30_11 k2_b30_11 k3_b30_11 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_12 : Iv := ⟨(3/8), (1/2), (18707/50000), (11811/20000), (2441/5000), (24521/25000), (13863/20000), (82667/100000), (7/16)⟩
theorem ok_b30_12 : okI P0 I_b30_12 = true := by decide +kernel
theorem w0_b30_12 : (iP1 P0 I_b30_12 T_b30).wf = true := by decide +kernel
theorem k0_b30_12 : check (.cut 2 .leaf .leaf) (iP1 P0 I_b30_12 T_b30) = true := by decide +kernel
theorem w1_b30_12 : (iP2 P0 I_b30_12 T_b30).wf = true := by decide +kernel
theorem k1_b30_12 : check .leaf (iP2 P0 I_b30_12 T_b30) = true := by decide +kernel
theorem w2_b30_12 : (iP3 P0 I_b30_12 T_b30).wf = true := by decide +kernel
theorem k2_b30_12 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P0 I_b30_12 T_b30) = true := by decide +kernel
theorem w3_b30_12 : (iP4 P0 I_b30_12 T_b30).wf = true := by decide +kernel
theorem k3_b30_12 : check (.cut 2 .leaf .leaf) (iP4 P0 I_b30_12 T_b30) = true := by decide +kernel
theorem bx_b30_12 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_12.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_12.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_12 w0_b30_12 w1_b30_12 w2_b30_12 w3_b30_12 k0_b30_12 k1_b30_12 k2_b30_12 k3_b30_12 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_13 : Iv := ⟨(1/2), (5/8), (2957/6250), (34813/50000), (59091/100000), (13863/20000), (47001/100000), (1798/3125), (9/16)⟩
theorem ok_b30_13 : okI P0 I_b30_13 = true := by decide +kernel
theorem w0_b30_13 : (iP1 P0 I_b30_13 T_b30).wf = true := by decide +kernel
theorem k0_b30_13 : check .leaf (iP1 P0 I_b30_13 T_b30) = true := by decide +kernel
theorem w1_b30_13 : (iP2 P0 I_b30_13 T_b30).wf = true := by decide +kernel
theorem k1_b30_13 : check .leaf (iP2 P0 I_b30_13 T_b30) = true := by decide +kernel
theorem w2_b30_13 : (iP3 P0 I_b30_13 T_b30).wf = true := by decide +kernel
theorem k2_b30_13 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P0 I_b30_13 T_b30) = true := by decide +kernel
theorem w3_b30_13 : (iP4 P0 I_b30_13 T_b30).wf = true := by decide +kernel
theorem k3_b30_13 : check (.cut 2 .leaf .leaf) (iP4 P0 I_b30_13 T_b30) = true := by decide +kernel
theorem bx_b30_13 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_13.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_13.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_13 w0_b30_13 w1_b30_13 w2_b30_13 w3_b30_13 k0_b30_13 k1_b30_13 k2_b30_13 k3_b30_13 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_14 : Iv := ⟨(5/8), (3/4), (56317/100000), (15837/20000), (13681/20000), (47001/100000), (28769/100000), (37469/100000), (11/16)⟩
theorem ok_b30_14 : okI P0 I_b30_14 = true := by decide +kernel
theorem w0_b30_14 : (iP1 P0 I_b30_14 T_b30).wf = true := by decide +kernel
theorem k0_b30_14 : check .leaf (iP1 P0 I_b30_14 T_b30) = true := by decide +kernel
theorem w1_b30_14 : (iP2 P0 I_b30_14 T_b30).wf = true := by decide +kernel
theorem k1_b30_14 : check .leaf (iP2 P0 I_b30_14 T_b30) = true := by decide +kernel
theorem w2_b30_14 : (iP3 P0 I_b30_14 T_b30).wf = true := by decide +kernel
theorem k2_b30_14 : check .leaf (iP3 P0 I_b30_14 T_b30) = true := by decide +kernel
theorem w3_b30_14 : (iP4 P0 I_b30_14 T_b30).wf = true := by decide +kernel
theorem k3_b30_14 : check .leaf (iP4 P0 I_b30_14 T_b30) = true := by decide +kernel
theorem bx_b30_14 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_14.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_14.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_14 w0_b30_14 w1_b30_14 w2_b30_14 w3_b30_14 k0_b30_14 k1_b30_14 k2_b30_14 k3_b30_14 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_15 : Iv := ⟨(3/4), (1), (64579/100000), (47967/50000), (40741/50000), (28769/100000), (0), (0), (1)⟩
theorem ok_b30_15 : okI P0 I_b30_15 = true := by decide +kernel
theorem w0_b30_15 : (iP1 P0 I_b30_15 T_b30).wf = true := by decide +kernel
theorem k0_b30_15 : check .leaf (iP1 P0 I_b30_15 T_b30) = true := by decide +kernel
theorem w1_b30_15 : (iP2 P0 I_b30_15 T_b30).wf = true := by decide +kernel
theorem k1_b30_15 : check .leaf (iP2 P0 I_b30_15 T_b30) = true := by decide +kernel
theorem w2_b30_15 : (iP3 P0 I_b30_15 T_b30).wf = true := by decide +kernel
theorem k2_b30_15 : check .leaf (iP3 P0 I_b30_15 T_b30) = true := by decide +kernel
theorem w3_b30_15 : (iP4 P0 I_b30_15 T_b30).wf = true := by decide +kernel
theorem k3_b30_15 : check .leaf (iP4 P0 I_b30_15 T_b30) = true := by decide +kernel
theorem bx_b30_15 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_15.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_15.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_15 w0_b30_15 w1_b30_15 w2_b30_15 w3_b30_15 k0_b30_15 k1_b30_15 k2_b30_15 k3_b30_15 M lo hi Y0 he0 he1 x0 x1 hr hw
end FPL.Disp.Mixed.Low
