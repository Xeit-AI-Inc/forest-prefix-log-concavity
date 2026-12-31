import FPL.Disp.Mixed.LowData

/-!
# 5.6(b) (computation) on [1.21, 1.61], part 003

Kernel checks of cells of the certificate of `FPL/Disp/Mixed/Low.lean`: on each cell four polynomials are positive.

S is claimed, not established.
-/

namespace FPL.Disp.Mixed.Low
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
def I_a30_4 : Iv := ⟨(1/64), (1/32), (117/6250), (1227/25000), (3403/100000), (415889/100000), (173287/50000), (375341/100000), (3/128)⟩
theorem ok_a30_4 : okI P0 I_a30_4 = true := by decide +kernel
theorem w0_a30_4 : (iP1 P0 I_a30_4 T_a30).wf = true := by decide +kernel
theorem k0_a30_4 : check .leaf (iP1 P0 I_a30_4 T_a30) = true := by decide +kernel
theorem w1_a30_4 : (iP2 P0 I_a30_4 T_a30).wf = true := by decide +kernel
theorem k1_a30_4 : check .leaf (iP2 P0 I_a30_4 T_a30) = true := by decide +kernel
theorem w2_a30_4 : (iP3 P0 I_a30_4 T_a30).wf = true := by decide +kernel
theorem k2_a30_4 : check .leaf (iP3 P0 I_a30_4 T_a30) = true := by decide +kernel
theorem w3_a30_4 : (iP4 P0 I_a30_4 T_a30).wf = true := by decide +kernel
theorem k3_a30_4 : check .leaf (iP4 P0 I_a30_4 T_a30) = true := by decide +kernel
theorem bx_a30_4 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_4.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_4.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_4 w0_a30_4 w1_a30_4 w2_a30_4 w3_a30_4 k0_a30_4 k1_a30_4 k2_a30_4 k3_a30_4 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_5 : Iv := ⟨(1/32), (1/16), (3711/100000), (9587/100000), (3347/50000), (173287/50000), (13863/5000), (153013/50000), (3/64)⟩
theorem ok_a30_5 : okI P0 I_a30_5 = true := by decide +kernel
theorem w0_a30_5 : (iP1 P0 I_a30_5 T_a30).wf = true := by decide +kernel
theorem k0_a30_5 : check (.cut 2 .leaf .leaf) (iP1 P0 I_a30_5 T_a30) = true := by decide +kernel
theorem w1_a30_5 : (iP2 P0 I_a30_5 T_a30).wf = true := by decide +kernel
theorem k1_a30_5 : check (.cut 2 .leaf .leaf) (iP2 P0 I_a30_5 T_a30) = true := by decide +kernel
theorem w2_a30_5 : (iP3 P0 I_a30_5 T_a30).wf = true := by decide +kernel
theorem k2_a30_5 : check .leaf (iP3 P0 I_a30_5 T_a30) = true := by decide +kernel
theorem w3_a30_5 : (iP4 P0 I_a30_5 T_a30).wf = true := by decide +kernel
theorem k3_a30_5 : check .leaf (iP4 P0 I_a30_5 T_a30) = true := by decide +kernel
theorem bx_a30_5 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_5.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_5.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_5 w0_a30_5 w1_a30_5 w2_a30_5 w3_a30_5 k0_a30_5 k1_a30_5 k2_a30_5 k3_a30_5 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_6 : Iv := ⟨(1/16), (3/32), (7289/100000), (14057/100000), (2683/25000), (13863/5000), (236713/100000), (7967/3125), (5/64)⟩
theorem ok_a30_6 : okI P0 I_a30_6 = true := by decide +kernel
theorem w0_a30_6 : (iP1 P0 I_a30_6 T_a30).wf = true := by decide +kernel
theorem k0_a30_6 : check (.cut 2 .leaf .leaf) (iP1 P0 I_a30_6 T_a30) = true := by decide +kernel
theorem w1_a30_6 : (iP2 P0 I_a30_6 T_a30).wf = true := by decide +kernel
theorem k1_a30_6 : check (.cut 2 .leaf .leaf) (iP2 P0 I_a30_6 T_a30) = true := by decide +kernel
theorem w2_a30_6 : (iP3 P0 I_a30_6 T_a30).wf = true := by decide +kernel
theorem k2_a30_6 : check .leaf (iP3 P0 I_a30_6 T_a30) = true := by decide +kernel
theorem w3_a30_6 : (iP4 P0 I_a30_6 T_a30).wf = true := by decide +kernel
theorem k3_a30_6 : check (.cut 2 .leaf .leaf) (iP4 P0 I_a30_6 T_a30) = true := by decide +kernel
theorem bx_a30_6 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_6.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_6.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_6 w0_a30_6 w1_a30_6 w2_a30_6 w3_a30_6 k0_a30_6 k1_a30_6 k2_a30_6 k3_a30_6 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_7 : Iv := ⟨(3/32), (1/8), (2149/20000), (573/3125), (14613/100000), (236713/100000), (41589/20000), (221297/100000), (7/64)⟩
theorem ok_a30_7 : okI P0 I_a30_7 = true := by decide +kernel
theorem w0_a30_7 : (iP1 P0 I_a30_7 T_a30).wf = true := by decide +kernel
theorem k0_a30_7 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_a30_7 T_a30) = true := by decide +kernel
theorem w1_a30_7 : (iP2 P0 I_a30_7 T_a30).wf = true := by decide +kernel
theorem k1_a30_7 : check (.cut 2 .leaf .leaf) (iP2 P0 I_a30_7 T_a30) = true := by decide +kernel
theorem w2_a30_7 : (iP3 P0 I_a30_7 T_a30).wf = true := by decide +kernel
theorem k2_a30_7 : check (.cut 2 .leaf .leaf) (iP3 P0 I_a30_7 T_a30) = true := by decide +kernel
theorem w3_a30_7 : (iP4 P0 I_a30_7 T_a30).wf = true := by decide +kernel
theorem k3_a30_7 : check (.cut 2 .leaf .leaf) (iP4 P0 I_a30_7 T_a30) = true := by decide +kernel
theorem bx_a30_7 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_7.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_7.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_7 w0_a30_7 w1_a30_7 w2_a30_7 w3_a30_7 k0_a30_7 k1_a30_7 k2_a30_7 k3_a30_7 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_8 : Iv := ⟨(1/8), (5/32), (3521/25000), (22439/100000), (367/2000), (41589/20000), (18563/10000), (39233/20000), (9/64)⟩
theorem ok_a30_8 : okI P0 I_a30_8 = true := by decide +kernel
theorem w0_a30_8 : (iP1 P0 I_a30_8 T_a30).wf = true := by decide +kernel
theorem k0_a30_8 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_a30_8 T_a30) = true := by decide +kernel
theorem w1_a30_8 : (iP2 P0 I_a30_8 T_a30).wf = true := by decide +kernel
theorem k1_a30_8 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P0 I_a30_8 T_a30) = true := by decide +kernel
theorem w2_a30_8 : (iP3 P0 I_a30_8 T_a30).wf = true := by decide +kernel
theorem k2_a30_8 : check (.cut 2 .leaf .leaf) (iP3 P0 I_a30_8 T_a30) = true := by decide +kernel
theorem w3_a30_8 : (iP4 P0 I_a30_8 T_a30).wf = true := by decide +kernel
theorem k3_a30_8 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P0 I_a30_8 T_a30) = true := by decide +kernel
theorem bx_a30_8 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_8.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_8.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_8 w0_a30_8 w1_a30_8 w2_a30_8 w3_a30_8 k0_a30_8 k1_a30_8 k2_a30_8 k3_a30_8 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_9 : Iv := ⟨(5/32), (3/16), (4329/25000), (1319/5000), (686/3125), (18563/10000), (83699/50000), (88049/50000), (11/64)⟩
theorem ok_a30_9 : okI P0 I_a30_9 = true := by decide +kernel
theorem w0_a30_9 : (iP1 P0 I_a30_9 T_a30).wf = true := by decide +kernel
theorem k0_a30_9 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_a30_9 T_a30) = true := by decide +kernel
theorem w1_a30_9 : (iP2 P0 I_a30_9 T_a30).wf = true := by decide +kernel
theorem k1_a30_9 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P0 I_a30_9 T_a30) = true := by decide +kernel
theorem w2_a30_9 : (iP3 P0 I_a30_9 T_a30).wf = true := by decide +kernel
theorem k2_a30_9 : check (.cut 2 .leaf .leaf) (iP3 P0 I_a30_9 T_a30) = true := by decide +kernel
theorem w3_a30_9 : (iP4 P0 I_a30_9 T_a30).wf = true := by decide +kernel
theorem k3_a30_9 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P0 I_a30_9 T_a30) = true := by decide +kernel
theorem bx_a30_9 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_9.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_9.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_9 w0_a30_9 w1_a30_9 w2_a30_9 w3_a30_9 k0_a30_9 k1_a30_9 k2_a30_9 k3_a30_9 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_10 : Iv := ⟨(3/16), (1/4), (10223/50000), (1353/4000), (27361/100000), (83699/50000), (13863/10000), (75991/50000), (7/32)⟩
theorem ok_a30_10 : okI P0 I_a30_10 = true := by decide +kernel
theorem w0_a30_10 : (iP1 P0 I_a30_10 T_a30).wf = true := by decide +kernel
theorem k0_a30_10 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_a30_10 T_a30) = true := by decide +kernel
theorem w1_a30_10 : (iP2 P0 I_a30_10 T_a30).wf = true := by decide +kernel
theorem k1_a30_10 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P0 I_a30_10 T_a30) = true := by decide +kernel
theorem w2_a30_10 : (iP3 P0 I_a30_10 T_a30).wf = true := by decide +kernel
theorem k2_a30_10 : check (.cut 2 .leaf .leaf) (iP3 P0 I_a30_10 T_a30) = true := by decide +kernel
theorem w3_a30_10 : (iP4 P0 I_a30_10 T_a30).wf = true := by decide +kernel
theorem k3_a30_10 : check (.cut 2 .leaf .leaf) (iP4 P0 I_a30_10 T_a30) = true := by decide +kernel
theorem bx_a30_10 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_10.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_10.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_10 w0_a30_10 w1_a30_10 w2_a30_10 w3_a30_10 k0_a30_10 k1_a30_10 k2_a30_10 k3_a30_10 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_11 : Iv := ⟨(1/4), (1/2), (6607/25000), (11811/20000), (11017/25000), (13863/10000), (13863/20000), (49041/50000), (3/8)⟩
theorem ok_a30_11 : okI P0 I_a30_11 = true := by decide +kernel
theorem w0_a30_11 : (iP1 P0 I_a30_11 T_a30).wf = true := by decide +kernel
theorem k0_a30_11 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_a30_11 T_a30) = true := by decide +kernel
theorem w1_a30_11 : (iP2 P0 I_a30_11 T_a30).wf = true := by decide +kernel
theorem k1_a30_11 : check (.cut 2 (.cut 1 .leaf .leaf) .leaf) (iP2 P0 I_a30_11 T_a30) = true := by decide +kernel
theorem w2_a30_11 : (iP3 P0 I_a30_11 T_a30).wf = true := by decide +kernel
theorem k2_a30_11 : check .leaf (iP3 P0 I_a30_11 T_a30) = true := by decide +kernel
theorem w3_a30_11 : (iP4 P0 I_a30_11 T_a30).wf = true := by decide +kernel
theorem k3_a30_11 : check (.cut 2 .leaf .leaf) (iP4 P0 I_a30_11 T_a30) = true := by decide +kernel
theorem bx_a30_11 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_11.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_11.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_11 w0_a30_11 w1_a30_11 w2_a30_11 w3_a30_11 k0_a30_11 k1_a30_11 k2_a30_11 k3_a30_11 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_12 : Iv := ⟨(1/2), (5/8), (2957/6250), (34813/50000), (59091/100000), (13863/20000), (47001/100000), (1798/3125), (9/16)⟩
theorem ok_a30_12 : okI P0 I_a30_12 = true := by decide +kernel
theorem w0_a30_12 : (iP1 P0 I_a30_12 T_a30).wf = true := by decide +kernel
theorem k0_a30_12 : check .leaf (iP1 P0 I_a30_12 T_a30) = true := by decide +kernel
theorem w1_a30_12 : (iP2 P0 I_a30_12 T_a30).wf = true := by decide +kernel
theorem k1_a30_12 : check .leaf (iP2 P0 I_a30_12 T_a30) = true := by decide +kernel
theorem w2_a30_12 : (iP3 P0 I_a30_12 T_a30).wf = true := by decide +kernel
theorem k2_a30_12 : check .leaf (iP3 P0 I_a30_12 T_a30) = true := by decide +kernel
theorem w3_a30_12 : (iP4 P0 I_a30_12 T_a30).wf = true := by decide +kernel
theorem k3_a30_12 : check .leaf (iP4 P0 I_a30_12 T_a30) = true := by decide +kernel
theorem bx_a30_12 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_12.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_12.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_12 w0_a30_12 w1_a30_12 w2_a30_12 w3_a30_12 k0_a30_12 k1_a30_12 k2_a30_12 k3_a30_12 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_13 : Iv := ⟨(5/8), (3/4), (56317/100000), (15837/20000), (13681/20000), (47001/100000), (28769/100000), (37469/100000), (11/16)⟩
theorem ok_a30_13 : okI P0 I_a30_13 = true := by decide +kernel
theorem w0_a30_13 : (iP1 P0 I_a30_13 T_a30).wf = true := by decide +kernel
theorem k0_a30_13 : check .leaf (iP1 P0 I_a30_13 T_a30) = true := by decide +kernel
theorem w1_a30_13 : (iP2 P0 I_a30_13 T_a30).wf = true := by decide +kernel
theorem k1_a30_13 : check .leaf (iP2 P0 I_a30_13 T_a30) = true := by decide +kernel
theorem w2_a30_13 : (iP3 P0 I_a30_13 T_a30).wf = true := by decide +kernel
theorem k2_a30_13 : check (.cut 2 .leaf .leaf) (iP3 P0 I_a30_13 T_a30) = true := by decide +kernel
theorem w3_a30_13 : (iP4 P0 I_a30_13 T_a30).wf = true := by decide +kernel
theorem k3_a30_13 : check (.cut 2 .leaf .leaf) (iP4 P0 I_a30_13 T_a30) = true := by decide +kernel
theorem bx_a30_13 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_13.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_13.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_13 w0_a30_13 w1_a30_13 w2_a30_13 w3_a30_13 k0_a30_13 k1_a30_13 k2_a30_13 k3_a30_13 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_14 : Iv := ⟨(3/4), (7/8), (64579/100000), (8791/10000), (3077/4000), (28769/100000), (6677/50000), (20763/100000), (13/16)⟩
theorem ok_a30_14 : okI P0 I_a30_14 = true := by decide +kernel
theorem w0_a30_14 : (iP1 P0 I_a30_14 T_a30).wf = true := by decide +kernel
theorem k0_a30_14 : check .leaf (iP1 P0 I_a30_14 T_a30) = true := by decide +kernel
theorem w1_a30_14 : (iP2 P0 I_a30_14 T_a30).wf = true := by decide +kernel
theorem k1_a30_14 : check .leaf (iP2 P0 I_a30_14 T_a30) = true := by decide +kernel
theorem w2_a30_14 : (iP3 P0 I_a30_14 T_a30).wf = true := by decide +kernel
theorem k2_a30_14 : check (.cut 2 .leaf .leaf) (iP3 P0 I_a30_14 T_a30) = true := by decide +kernel
theorem w3_a30_14 : (iP4 P0 I_a30_14 T_a30).wf = true := by decide +kernel
theorem k3_a30_14 : check (.cut 2 .leaf .leaf) (iP4 P0 I_a30_14 T_a30) = true := by decide +kernel
theorem bx_a30_14 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_14.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_14.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_14 w0_a30_14 w1_a30_14 w2_a30_14 w3_a30_14 k0_a30_14 k1_a30_14 k2_a30_14 k3_a30_14 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_15 : Iv := ⟨(7/8), (1), (72209/100000), (47967/50000), (3391/4000), (6677/50000), (0), (0), (1)⟩
theorem ok_a30_15 : okI P0 I_a30_15 = true := by decide +kernel
theorem w0_a30_15 : (iP1 P0 I_a30_15 T_a30).wf = true := by decide +kernel
theorem k0_a30_15 : check .leaf (iP1 P0 I_a30_15 T_a30) = true := by decide +kernel
theorem w1_a30_15 : (iP2 P0 I_a30_15 T_a30).wf = true := by decide +kernel
theorem k1_a30_15 : check .leaf (iP2 P0 I_a30_15 T_a30) = true := by decide +kernel
theorem w2_a30_15 : (iP3 P0 I_a30_15 T_a30).wf = true := by decide +kernel
theorem k2_a30_15 : check (.cut 2 .leaf .leaf) (iP3 P0 I_a30_15 T_a30) = true := by decide +kernel
theorem w3_a30_15 : (iP4 P0 I_a30_15 T_a30).wf = true := by decide +kernel
theorem k3_a30_15 : check (.cut 2 .leaf .leaf) (iP4 P0 I_a30_15 T_a30) = true := by decide +kernel
theorem bx_a30_15 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_15.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_15.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_15 w0_a30_15 w1_a30_15 w2_a30_15 w3_a30_15 k0_a30_15 k1_a30_15 k2_a30_15 k3_a30_15 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_0 : Iv := ⟨(0), (1/512), (0), (313/100000), (79/50000), (0), (623833/100000), (77979/12500), (1)⟩
theorem ok_b30_0 : okT P0 I_b30_0 = true := by decide +kernel
theorem w0_b30_0 : (tP1 P0 I_b30_0 T_b30).wf = true := by decide +kernel
theorem k0_b30_0 : check .leaf (tP1 P0 I_b30_0 T_b30) = true := by decide +kernel
theorem w1_b30_0 : (tP2 P0 I_b30_0 T_b30).wf = true := by decide +kernel
theorem k1_b30_0 : check .leaf (tP2 P0 I_b30_0 T_b30) = true := by decide +kernel
theorem w2_b30_0 : (tP3 P0 I_b30_0 T_b30).wf = true := by decide +kernel
theorem k2_b30_0 : check .leaf (tP3 P0 I_b30_0 T_b30) = true := by decide +kernel
theorem w3_b30_0 : (tP4 P0 I_b30_0 T_b30).wf = true := by decide +kernel
theorem k3_b30_0 : check .leaf (tP4 P0 I_b30_0 T_b30) = true := by decide +kernel
theorem bx_b30_0 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he1 : Real.exp (-Y) ≤ (I_b30_0.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  tail_sound ok_b30_0 w0_b30_0 w1_b30_0 w2_b30_0 w3_b30_0 k0_b30_0 k1_b30_0 k2_b30_0 k3_b30_0 M lo hi Y0 he1 x0 x1 hr
def I_b30_1 : Iv := ⟨(1/512), (1/256), (47/20000), (313/50000), (27/6250), (623833/100000), (277259/50000), (116657/20000), (3/1024)⟩
theorem ok_b30_1 : okI P0 I_b30_1 = true := by decide +kernel
theorem w0_b30_1 : (iP1 P0 I_b30_1 T_b30).wf = true := by decide +kernel
theorem k0_b30_1 : check .leaf (iP1 P0 I_b30_1 T_b30) = true := by decide +kernel
theorem w1_b30_1 : (iP2 P0 I_b30_1 T_b30).wf = true := by decide +kernel
theorem k1_b30_1 : check .leaf (iP2 P0 I_b30_1 T_b30) = true := by decide +kernel
theorem w2_b30_1 : (iP3 P0 I_b30_1 T_b30).wf = true := by decide +kernel
theorem k2_b30_1 : check .leaf (iP3 P0 I_b30_1 T_b30) = true := by decide +kernel
theorem w3_b30_1 : (iP4 P0 I_b30_1 T_b30).wf = true := by decide +kernel
theorem k3_b30_1 : check .leaf (iP4 P0 I_b30_1 T_b30) = true := by decide +kernel
theorem bx_b30_1 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_1.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_1.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_1 w0_b30_1 w1_b30_1 w2_b30_1 w3_b30_1 k0_b30_1 k1_b30_1 k2_b30_1 k3_b30_1 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_2 : Iv := ⟨(1/256), (1/128), (471/100000), (1249/100000), (431/50000), (277259/50000), (121301/25000), (513971/100000), (3/512)⟩
theorem ok_b30_2 : okI P0 I_b30_2 = true := by decide +kernel
theorem w0_b30_2 : (iP1 P0 I_b30_2 T_b30).wf = true := by decide +kernel
theorem k0_b30_2 : check .leaf (iP1 P0 I_b30_2 T_b30) = true := by decide +kernel
theorem w1_b30_2 : (iP2 P0 I_b30_2 T_b30).wf = true := by decide +kernel
theorem k1_b30_2 : check .leaf (iP2 P0 I_b30_2 T_b30) = true := by decide +kernel
theorem w2_b30_2 : (iP3 P0 I_b30_2 T_b30).wf = true := by decide +kernel
theorem k2_b30_2 : check .leaf (iP3 P0 I_b30_2 T_b30) = true := by decide +kernel
theorem w3_b30_2 : (iP4 P0 I_b30_2 T_b30).wf = true := by decide +kernel
theorem k3_b30_2 : check .leaf (iP4 P0 I_b30_2 T_b30) = true := by decide +kernel
theorem bx_b30_2 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_2.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_2.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_2 w0_b30_2 w1_b30_2 w2_b30_2 w3_b30_2 k0_b30_2 k1_b30_2 k2_b30_2 k3_b30_2 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_3 : Iv := ⟨(1/128), (1/64), (47/5000), (621/25000), (429/25000), (121301/25000), (415889/100000), (27791/6250), (3/256)⟩
theorem ok_b30_3 : okI P0 I_b30_3 = true := by decide +kernel
theorem w0_b30_3 : (iP1 P0 I_b30_3 T_b30).wf = true := by decide +kernel
theorem k0_b30_3 : check .leaf (iP1 P0 I_b30_3 T_b30) = true := by decide +kernel
theorem w1_b30_3 : (iP2 P0 I_b30_3 T_b30).wf = true := by decide +kernel
theorem k1_b30_3 : check .leaf (iP2 P0 I_b30_3 T_b30) = true := by decide +kernel
theorem w2_b30_3 : (iP3 P0 I_b30_3 T_b30).wf = true := by decide +kernel
theorem k2_b30_3 : check .leaf (iP3 P0 I_b30_3 T_b30) = true := by decide +kernel
theorem w3_b30_3 : (iP4 P0 I_b30_3 T_b30).wf = true := by decide +kernel
theorem k3_b30_3 : check .leaf (iP4 P0 I_b30_3 T_b30) = true := by decide +kernel
theorem bx_b30_3 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_3.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_3.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_3 w0_b30_3 w1_b30_3 w2_b30_3 w3_b30_3 k0_b30_3 k1_b30_3 k2_b30_3 k3_b30_3 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_4 : Iv := ⟨(1/64), (1/32), (117/6250), (1227/25000), (3403/100000), (415889/100000), (173287/50000), (375341/100000), (3/128)⟩
theorem ok_b30_4 : okI P0 I_b30_4 = true := by decide +kernel
theorem w0_b30_4 : (iP1 P0 I_b30_4 T_b30).wf = true := by decide +kernel
theorem k0_b30_4 : check .leaf (iP1 P0 I_b30_4 T_b30) = true := by decide +kernel
theorem w1_b30_4 : (iP2 P0 I_b30_4 T_b30).wf = true := by decide +kernel
theorem k1_b30_4 : check .leaf (iP2 P0 I_b30_4 T_b30) = true := by decide +kernel
theorem w2_b30_4 : (iP3 P0 I_b30_4 T_b30).wf = true := by decide +kernel
theorem k2_b30_4 : check .leaf (iP3 P0 I_b30_4 T_b30) = true := by decide +kernel
theorem w3_b30_4 : (iP4 P0 I_b30_4 T_b30).wf = true := by decide +kernel
theorem k3_b30_4 : check .leaf (iP4 P0 I_b30_4 T_b30) = true := by decide +kernel
theorem bx_b30_4 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_4.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_4.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_4 w0_b30_4 w1_b30_4 w2_b30_4 w3_b30_4 k0_b30_4 k1_b30_4 k2_b30_4 k3_b30_4 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_5 : Iv := ⟨(1/32), (1/16), (3711/100000), (9587/100000), (3347/50000), (173287/50000), (13863/5000), (153013/50000), (3/64)⟩
theorem ok_b30_5 : okI P0 I_b30_5 = true := by decide +kernel
theorem w0_b30_5 : (iP1 P0 I_b30_5 T_b30).wf = true := by decide +kernel
theorem k0_b30_5 : check (.cut 2 .leaf .leaf) (iP1 P0 I_b30_5 T_b30) = true := by decide +kernel
theorem w1_b30_5 : (iP2 P0 I_b30_5 T_b30).wf = true := by decide +kernel
theorem k1_b30_5 : check (.cut 2 .leaf .leaf) (iP2 P0 I_b30_5 T_b30) = true := by decide +kernel
theorem w2_b30_5 : (iP3 P0 I_b30_5 T_b30).wf = true := by decide +kernel
theorem k2_b30_5 : check .leaf (iP3 P0 I_b30_5 T_b30) = true := by decide +kernel
theorem w3_b30_5 : (iP4 P0 I_b30_5 T_b30).wf = true := by decide +kernel
theorem k3_b30_5 : check .leaf (iP4 P0 I_b30_5 T_b30) = true := by decide +kernel
theorem bx_b30_5 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_5.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_5.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_5 w0_b30_5 w1_b30_5 w2_b30_5 w3_b30_5 k0_b30_5 k1_b30_5 k2_b30_5 k3_b30_5 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_6 : Iv := ⟨(1/16), (3/32), (7289/100000), (14057/100000), (2683/25000), (13863/5000), (236713/100000), (7967/3125), (5/64)⟩
theorem ok_b30_6 : okI P0 I_b30_6 = true := by decide +kernel
theorem w0_b30_6 : (iP1 P0 I_b30_6 T_b30).wf = true := by decide +kernel
theorem k0_b30_6 : check (.cut 2 .leaf .leaf) (iP1 P0 I_b30_6 T_b30) = true := by decide +kernel
theorem w1_b30_6 : (iP2 P0 I_b30_6 T_b30).wf = true := by decide +kernel
theorem k1_b30_6 : check (.cut 2 .leaf .leaf) (iP2 P0 I_b30_6 T_b30) = true := by decide +kernel
theorem w2_b30_6 : (iP3 P0 I_b30_6 T_b30).wf = true := by decide +kernel
theorem k2_b30_6 : check .leaf (iP3 P0 I_b30_6 T_b30) = true := by decide +kernel
theorem w3_b30_6 : (iP4 P0 I_b30_6 T_b30).wf = true := by decide +kernel
theorem k3_b30_6 : check (.cut 2 .leaf .leaf) (iP4 P0 I_b30_6 T_b30) = true := by decide +kernel
theorem bx_b30_6 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_6.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_6.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_6 w0_b30_6 w1_b30_6 w2_b30_6 w3_b30_6 k0_b30_6 k1_b30_6 k2_b30_6 k3_b30_6 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_7 : Iv := ⟨(3/32), (1/8), (2149/20000), (573/3125), (14613/100000), (236713/100000), (41589/20000), (221297/100000), (7/64)⟩
theorem ok_b30_7 : okI P0 I_b30_7 = true := by decide +kernel
theorem w0_b30_7 : (iP1 P0 I_b30_7 T_b30).wf = true := by decide +kernel
theorem k0_b30_7 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_b30_7 T_b30) = true := by decide +kernel
theorem w1_b30_7 : (iP2 P0 I_b30_7 T_b30).wf = true := by decide +kernel
theorem k1_b30_7 : check (.cut 2 .leaf .leaf) (iP2 P0 I_b30_7 T_b30) = true := by decide +kernel
theorem w2_b30_7 : (iP3 P0 I_b30_7 T_b30).wf = true := by decide +kernel
theorem k2_b30_7 : check (.cut 2 .leaf .leaf) (iP3 P0 I_b30_7 T_b30) = true := by decide +kernel
theorem w3_b30_7 : (iP4 P0 I_b30_7 T_b30).wf = true := by decide +kernel
theorem k3_b30_7 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P0 I_b30_7 T_b30) = true := by decide +kernel
theorem bx_b30_7 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_7.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_7.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_7 w0_b30_7 w1_b30_7 w2_b30_7 w3_b30_7 k0_b30_7 k1_b30_7 k2_b30_7 k3_b30_7 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_8 : Iv := ⟨(1/8), (5/32), (3521/25000), (22439/100000), (367/2000), (41589/20000), (18563/10000), (39233/20000), (9/64)⟩
theorem ok_b30_8 : okI P0 I_b30_8 = true := by decide +kernel
theorem w0_b30_8 : (iP1 P0 I_b30_8 T_b30).wf = true := by decide +kernel
theorem k0_b30_8 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_b30_8 T_b30) = true := by decide +kernel
theorem w1_b30_8 : (iP2 P0 I_b30_8 T_b30).wf = true := by decide +kernel
theorem k1_b30_8 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P0 I_b30_8 T_b30) = true := by decide +kernel
theorem w2_b30_8 : (iP3 P0 I_b30_8 T_b30).wf = true := by decide +kernel
theorem k2_b30_8 : check (.cut 2 .leaf .leaf) (iP3 P0 I_b30_8 T_b30) = true := by decide +kernel
theorem w3_b30_8 : (iP4 P0 I_b30_8 T_b30).wf = true := by decide +kernel
theorem k3_b30_8 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP4 P0 I_b30_8 T_b30) = true := by decide +kernel
theorem bx_b30_8 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_8.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_8.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_8 w0_b30_8 w1_b30_8 w2_b30_8 w3_b30_8 k0_b30_8 k1_b30_8 k2_b30_8 k3_b30_8 M lo hi Y0 he0 he1 x0 x1 hr hw
end FPL.Disp.Mixed.Low
