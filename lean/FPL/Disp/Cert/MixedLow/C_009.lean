import FPL.Disp.Mixed.LowData

/-!
# 5.6(b) (computation) on [1.21, 1.61], part 009

Kernel checks of cells of the certificate of `FPL/Disp/Mixed/Low.lean`: on each cell four polynomials are positive.

S is claimed, not established.
-/

namespace FPL.Disp.Mixed.Low
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
def I_c24_13 : Iv := ⟨(1/4), (5/16), (6607/25000), (20377/50000), (33849/100000), (13863/10000), (29079/25000), (2537/2000), (9/32)⟩
theorem ok_c24_13 : okI P0 I_c24_13 = true := by decide +kernel
theorem w0_c24_13 : (iP1 P0 I_c24_13 T_c24).wf = true := by decide +kernel
theorem k0_c24_13 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_c24_13 T_c24) = true := by decide +kernel
theorem w1_c24_13 : (iP2 P0 I_c24_13 T_c24).wf = true := by decide +kernel
theorem k1_c24_13 : check (.cut 2 .leaf .leaf) (iP2 P0 I_c24_13 T_c24) = true := by decide +kernel
theorem w2_c24_13 : (iP3 P0 I_c24_13 T_c24).wf = true := by decide +kernel
theorem k2_c24_13 : check (.cut 2 .leaf .leaf) (iP3 P0 I_c24_13 T_c24) = true := by decide +kernel
theorem w3_c24_13 : (iP4 P0 I_c24_13 T_c24).wf = true := by decide +kernel
theorem k3_c24_13 : check (.cut 2 .leaf .leaf) (iP4 P0 I_c24_13 T_c24) = true := by decide +kernel
theorem bx_c24_13 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_13.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_13.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_13 w0_c24_13 w1_c24_13 w2_c24_13 w3_c24_13 k0_c24_13 k1_c24_13 k2_c24_13 k3_c24_13 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_14 : Iv := ⟨(5/16), (3/8), (4009/12500), (23617/50000), (39941/100000), (29079/25000), (24521/25000), (106783/100000), (11/32)⟩
theorem ok_c24_14 : okI P0 I_c24_14 = true := by decide +kernel
theorem w0_c24_14 : (iP1 P0 I_c24_14 T_c24).wf = true := by decide +kernel
theorem k0_c24_14 : check (.cut 2 .leaf .leaf) (iP1 P0 I_c24_14 T_c24) = true := by decide +kernel
theorem w1_c24_14 : (iP2 P0 I_c24_14 T_c24).wf = true := by decide +kernel
theorem k1_c24_14 : check (.cut 2 .leaf .leaf) (iP2 P0 I_c24_14 T_c24) = true := by decide +kernel
theorem w2_c24_14 : (iP3 P0 I_c24_14 T_c24).wf = true := by decide +kernel
theorem k2_c24_14 : check (.cut 2 .leaf .leaf) (iP3 P0 I_c24_14 T_c24) = true := by decide +kernel
theorem w3_c24_14 : (iP4 P0 I_c24_14 T_c24).wf = true := by decide +kernel
theorem k3_c24_14 : check (.cut 2 .leaf .leaf) (iP4 P0 I_c24_14 T_c24) = true := by decide +kernel
theorem bx_c24_14 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_14.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_14.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_14 w0_c24_14 w1_c24_14 w2_c24_14 w3_c24_14 k0_c24_14 k1_c24_14 k2_c24_14 k3_c24_14 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_15 : Iv := ⟨(3/8), (1/2), (18707/50000), (11811/20000), (2441/5000), (24521/25000), (13863/20000), (82667/100000), (7/16)⟩
theorem ok_c24_15 : okI P0 I_c24_15 = true := by decide +kernel
theorem w0_c24_15 : (iP1 P0 I_c24_15 T_c24).wf = true := by decide +kernel
theorem k0_c24_15 : check .leaf (iP1 P0 I_c24_15 T_c24) = true := by decide +kernel
theorem w1_c24_15 : (iP2 P0 I_c24_15 T_c24).wf = true := by decide +kernel
theorem k1_c24_15 : check .leaf (iP2 P0 I_c24_15 T_c24) = true := by decide +kernel
theorem w2_c24_15 : (iP3 P0 I_c24_15 T_c24).wf = true := by decide +kernel
theorem k2_c24_15 : check (.cut 2 .leaf .leaf) (iP3 P0 I_c24_15 T_c24) = true := by decide +kernel
theorem w3_c24_15 : (iP4 P0 I_c24_15 T_c24).wf = true := by decide +kernel
theorem k3_c24_15 : check (.cut 2 .leaf .leaf) (iP4 P0 I_c24_15 T_c24) = true := by decide +kernel
theorem bx_c24_15 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_15.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_15.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_15 w0_c24_15 w1_c24_15 w2_c24_15 w3_c24_15 k0_c24_15 k1_c24_15 k2_c24_15 k3_c24_15 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_16 : Iv := ⟨(1/2), (5/8), (2957/6250), (34813/50000), (59091/100000), (13863/20000), (47001/100000), (1798/3125), (9/16)⟩
theorem ok_c24_16 : okI P0 I_c24_16 = true := by decide +kernel
theorem w0_c24_16 : (iP1 P0 I_c24_16 T_c24).wf = true := by decide +kernel
theorem k0_c24_16 : check .leaf (iP1 P0 I_c24_16 T_c24) = true := by decide +kernel
theorem w1_c24_16 : (iP2 P0 I_c24_16 T_c24).wf = true := by decide +kernel
theorem k1_c24_16 : check .leaf (iP2 P0 I_c24_16 T_c24) = true := by decide +kernel
theorem w2_c24_16 : (iP3 P0 I_c24_16 T_c24).wf = true := by decide +kernel
theorem k2_c24_16 : check (.cut 2 .leaf .leaf) (iP3 P0 I_c24_16 T_c24) = true := by decide +kernel
theorem w3_c24_16 : (iP4 P0 I_c24_16 T_c24).wf = true := by decide +kernel
theorem k3_c24_16 : check (.cut 2 .leaf .leaf) (iP4 P0 I_c24_16 T_c24) = true := by decide +kernel
theorem bx_c24_16 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_16.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_16.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_16 w0_c24_16 w1_c24_16 w2_c24_16 w3_c24_16 k0_c24_16 k1_c24_16 k2_c24_16 k3_c24_16 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_17 : Iv := ⟨(5/8), (3/4), (56317/100000), (15837/20000), (13681/20000), (47001/100000), (28769/100000), (37469/100000), (11/16)⟩
theorem ok_c24_17 : okI P0 I_c24_17 = true := by decide +kernel
theorem w0_c24_17 : (iP1 P0 I_c24_17 T_c24).wf = true := by decide +kernel
theorem k0_c24_17 : check .leaf (iP1 P0 I_c24_17 T_c24) = true := by decide +kernel
theorem w1_c24_17 : (iP2 P0 I_c24_17 T_c24).wf = true := by decide +kernel
theorem k1_c24_17 : check .leaf (iP2 P0 I_c24_17 T_c24) = true := by decide +kernel
theorem w2_c24_17 : (iP3 P0 I_c24_17 T_c24).wf = true := by decide +kernel
theorem k2_c24_17 : check .leaf (iP3 P0 I_c24_17 T_c24) = true := by decide +kernel
theorem w3_c24_17 : (iP4 P0 I_c24_17 T_c24).wf = true := by decide +kernel
theorem k3_c24_17 : check .leaf (iP4 P0 I_c24_17 T_c24) = true := by decide +kernel
theorem bx_c24_17 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_17.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_17.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_17 w0_c24_17 w1_c24_17 w2_c24_17 w3_c24_17 k0_c24_17 k1_c24_17 k2_c24_17 k3_c24_17 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_18 : Iv := ⟨(3/4), (1), (64579/100000), (47967/50000), (40741/50000), (28769/100000), (0), (0), (1)⟩
theorem ok_c24_18 : okI P0 I_c24_18 = true := by decide +kernel
theorem w0_c24_18 : (iP1 P0 I_c24_18 T_c24).wf = true := by decide +kernel
theorem k0_c24_18 : check .leaf (iP1 P0 I_c24_18 T_c24) = true := by decide +kernel
theorem w1_c24_18 : (iP2 P0 I_c24_18 T_c24).wf = true := by decide +kernel
theorem k1_c24_18 : check .leaf (iP2 P0 I_c24_18 T_c24) = true := by decide +kernel
theorem w2_c24_18 : (iP3 P0 I_c24_18 T_c24).wf = true := by decide +kernel
theorem k2_c24_18 : check .leaf (iP3 P0 I_c24_18 T_c24) = true := by decide +kernel
theorem w3_c24_18 : (iP4 P0 I_c24_18 T_c24).wf = true := by decide +kernel
theorem k3_c24_18 : check .leaf (iP4 P0 I_c24_18 T_c24) = true := by decide +kernel
theorem bx_c24_18 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_18.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_18.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_18 w0_c24_18 w1_c24_18 w2_c24_18 w3_c24_18 k0_c24_18 k1_c24_18 k2_c24_18 k3_c24_18 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r24_0 : Iv := ⟨(0), (1/128), (0), (1249/100000), (157/25000), (0), (121301/25000), (242601/50000), (1)⟩
theorem ok_r24_0 : okT P0 I_r24_0 = true := by decide +kernel
theorem w0_r24_0 : (tP1 P0 I_r24_0 T_r24).wf = true := by decide +kernel
theorem k0_r24_0 : check .leaf (tP1 P0 I_r24_0 T_r24) = true := by decide +kernel
theorem w1_r24_0 : (tP2 P0 I_r24_0 T_r24).wf = true := by decide +kernel
theorem k1_r24_0 : check .leaf (tP2 P0 I_r24_0 T_r24) = true := by decide +kernel
theorem w2_r24_0 : (tP3 P0 I_r24_0 T_r24).wf = true := by decide +kernel
theorem k2_r24_0 : check .leaf (tP3 P0 I_r24_0 T_r24) = true := by decide +kernel
theorem w3_r24_0 : (tP4 P0 I_r24_0 T_r24).wf = true := by decide +kernel
theorem k3_r24_0 : check .leaf (tP4 P0 I_r24_0 T_r24) = true := by decide +kernel
theorem bx_r24_0 {l Y x w1 w2 : ℝ} (M : MsgOk T_r24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he1 : Real.exp (-Y) ≤ (I_r24_0.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r24 l Y x w1 w2 :=
  tail_sound ok_r24_0 w0_r24_0 w1_r24_0 w2_r24_0 w3_r24_0 k0_r24_0 k1_r24_0 k2_r24_0 k3_r24_0 M lo hi Y0 he1 x0 x1 hr
def I_r24_1 : Iv := ⟨(1/128), (1/64), (47/5000), (621/25000), (429/25000), (121301/25000), (415889/100000), (27791/6250), (3/256)⟩
theorem ok_r24_1 : okI P0 I_r24_1 = true := by decide +kernel
theorem w0_r24_1 : (iP1 P0 I_r24_1 T_r24).wf = true := by decide +kernel
theorem k0_r24_1 : check .leaf (iP1 P0 I_r24_1 T_r24) = true := by decide +kernel
theorem w1_r24_1 : (iP2 P0 I_r24_1 T_r24).wf = true := by decide +kernel
theorem k1_r24_1 : check .leaf (iP2 P0 I_r24_1 T_r24) = true := by decide +kernel
theorem w2_r24_1 : (iP3 P0 I_r24_1 T_r24).wf = true := by decide +kernel
theorem k2_r24_1 : check .leaf (iP3 P0 I_r24_1 T_r24) = true := by decide +kernel
theorem w3_r24_1 : (iP4 P0 I_r24_1 T_r24).wf = true := by decide +kernel
theorem k3_r24_1 : check .leaf (iP4 P0 I_r24_1 T_r24) = true := by decide +kernel
theorem bx_r24_1 {l Y x w1 w2 : ℝ} (M : MsgOk T_r24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r24_1.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r24_1.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r24 l Y x w1 w2 :=
  int_sound ok_r24_1 w0_r24_1 w1_r24_1 w2_r24_1 w3_r24_1 k0_r24_1 k1_r24_1 k2_r24_1 k3_r24_1 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r24_2 : Iv := ⟨(1/64), (1/32), (117/6250), (1227/25000), (3403/100000), (415889/100000), (173287/50000), (375341/100000), (3/128)⟩
theorem ok_r24_2 : okI P0 I_r24_2 = true := by decide +kernel
theorem w0_r24_2 : (iP1 P0 I_r24_2 T_r24).wf = true := by decide +kernel
theorem k0_r24_2 : check .leaf (iP1 P0 I_r24_2 T_r24) = true := by decide +kernel
theorem w1_r24_2 : (iP2 P0 I_r24_2 T_r24).wf = true := by decide +kernel
theorem k1_r24_2 : check .leaf (iP2 P0 I_r24_2 T_r24) = true := by decide +kernel
theorem w2_r24_2 : (iP3 P0 I_r24_2 T_r24).wf = true := by decide +kernel
theorem k2_r24_2 : check .leaf (iP3 P0 I_r24_2 T_r24) = true := by decide +kernel
theorem w3_r24_2 : (iP4 P0 I_r24_2 T_r24).wf = true := by decide +kernel
theorem k3_r24_2 : check .leaf (iP4 P0 I_r24_2 T_r24) = true := by decide +kernel
theorem bx_r24_2 {l Y x w1 w2 : ℝ} (M : MsgOk T_r24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r24_2.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r24_2.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r24 l Y x w1 w2 :=
  int_sound ok_r24_2 w0_r24_2 w1_r24_2 w2_r24_2 w3_r24_2 k0_r24_2 k1_r24_2 k2_r24_2 k3_r24_2 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r24_3 : Iv := ⟨(1/32), (1/16), (3711/100000), (9587/100000), (3347/50000), (173287/50000), (13863/5000), (153013/50000), (3/64)⟩
theorem ok_r24_3 : okI P0 I_r24_3 = true := by decide +kernel
theorem w0_r24_3 : (iP1 P0 I_r24_3 T_r24).wf = true := by decide +kernel
theorem k0_r24_3 : check .leaf (iP1 P0 I_r24_3 T_r24) = true := by decide +kernel
theorem w1_r24_3 : (iP2 P0 I_r24_3 T_r24).wf = true := by decide +kernel
theorem k1_r24_3 : check .leaf (iP2 P0 I_r24_3 T_r24) = true := by decide +kernel
theorem w2_r24_3 : (iP3 P0 I_r24_3 T_r24).wf = true := by decide +kernel
theorem k2_r24_3 : check .leaf (iP3 P0 I_r24_3 T_r24) = true := by decide +kernel
theorem w3_r24_3 : (iP4 P0 I_r24_3 T_r24).wf = true := by decide +kernel
theorem k3_r24_3 : check .leaf (iP4 P0 I_r24_3 T_r24) = true := by decide +kernel
theorem bx_r24_3 {l Y x w1 w2 : ℝ} (M : MsgOk T_r24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r24_3.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r24_3.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r24 l Y x w1 w2 :=
  int_sound ok_r24_3 w0_r24_3 w1_r24_3 w2_r24_3 w3_r24_3 k0_r24_3 k1_r24_3 k2_r24_3 k3_r24_3 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r24_4 : Iv := ⟨(1/16), (1/8), (7289/100000), (573/3125), (6483/50000), (13863/5000), (41589/20000), (29589/12500), (3/32)⟩
theorem ok_r24_4 : okI P0 I_r24_4 = true := by decide +kernel
theorem w0_r24_4 : (iP1 P0 I_r24_4 T_r24).wf = true := by decide +kernel
theorem k0_r24_4 : check .leaf (iP1 P0 I_r24_4 T_r24) = true := by decide +kernel
theorem w1_r24_4 : (iP2 P0 I_r24_4 T_r24).wf = true := by decide +kernel
theorem k1_r24_4 : check .leaf (iP2 P0 I_r24_4 T_r24) = true := by decide +kernel
theorem w2_r24_4 : (iP3 P0 I_r24_4 T_r24).wf = true := by decide +kernel
theorem k2_r24_4 : check .leaf (iP3 P0 I_r24_4 T_r24) = true := by decide +kernel
theorem w3_r24_4 : (iP4 P0 I_r24_4 T_r24).wf = true := by decide +kernel
theorem k3_r24_4 : check .leaf (iP4 P0 I_r24_4 T_r24) = true := by decide +kernel
theorem bx_r24_4 {l Y x w1 w2 : ℝ} (M : MsgOk T_r24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r24_4.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r24_4.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r24 l Y x w1 w2 :=
  int_sound ok_r24_4 w0_r24_4 w1_r24_4 w2_r24_4 w3_r24_4 k0_r24_4 k1_r24_4 k2_r24_4 k3_r24_4 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r24_5 : Iv := ⟨(1/8), (1/4), (3521/25000), (1353/4000), (12221/50000), (41589/20000), (13863/10000), (167397/100000), (3/16)⟩
theorem ok_r24_5 : okI P0 I_r24_5 = true := by decide +kernel
theorem w0_r24_5 : (iP1 P0 I_r24_5 T_r24).wf = true := by decide +kernel
theorem k0_r24_5 : check .leaf (iP1 P0 I_r24_5 T_r24) = true := by decide +kernel
theorem w1_r24_5 : (iP2 P0 I_r24_5 T_r24).wf = true := by decide +kernel
theorem k1_r24_5 : check .leaf (iP2 P0 I_r24_5 T_r24) = true := by decide +kernel
theorem w2_r24_5 : (iP3 P0 I_r24_5 T_r24).wf = true := by decide +kernel
theorem k2_r24_5 : check .leaf (iP3 P0 I_r24_5 T_r24) = true := by decide +kernel
theorem w3_r24_5 : (iP4 P0 I_r24_5 T_r24).wf = true := by decide +kernel
theorem k3_r24_5 : check .leaf (iP4 P0 I_r24_5 T_r24) = true := by decide +kernel
theorem bx_r24_5 {l Y x w1 w2 : ℝ} (M : MsgOk T_r24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r24_5.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r24_5.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r24 l Y x w1 w2 :=
  int_sound ok_r24_5 w0_r24_5 w1_r24_5 w2_r24_5 w3_r24_5 k0_r24_5 k1_r24_5 k2_r24_5 k3_r24_5 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r24_6 : Iv := ⟨(1/4), (1/2), (6607/25000), (11811/20000), (11017/25000), (13863/10000), (13863/20000), (49041/50000), (3/8)⟩
theorem ok_r24_6 : okI P0 I_r24_6 = true := by decide +kernel
theorem w0_r24_6 : (iP1 P0 I_r24_6 T_r24).wf = true := by decide +kernel
theorem k0_r24_6 : check .leaf (iP1 P0 I_r24_6 T_r24) = true := by decide +kernel
theorem w1_r24_6 : (iP2 P0 I_r24_6 T_r24).wf = true := by decide +kernel
theorem k1_r24_6 : check .leaf (iP2 P0 I_r24_6 T_r24) = true := by decide +kernel
theorem w2_r24_6 : (iP3 P0 I_r24_6 T_r24).wf = true := by decide +kernel
theorem k2_r24_6 : check .leaf (iP3 P0 I_r24_6 T_r24) = true := by decide +kernel
theorem w3_r24_6 : (iP4 P0 I_r24_6 T_r24).wf = true := by decide +kernel
theorem k3_r24_6 : check .leaf (iP4 P0 I_r24_6 T_r24) = true := by decide +kernel
theorem bx_r24_6 {l Y x w1 w2 : ℝ} (M : MsgOk T_r24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r24_6.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r24_6.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r24 l Y x w1 w2 :=
  int_sound ok_r24_6 w0_r24_6 w1_r24_6 w2_r24_6 w3_r24_6 k0_r24_6 k1_r24_6 k2_r24_6 k3_r24_6 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r24_7 : Iv := ⟨(1/2), (3/4), (2957/6250), (15837/20000), (32257/50000), (13863/20000), (28769/100000), (47/100), (5/8)⟩
theorem ok_r24_7 : okI P0 I_r24_7 = true := by decide +kernel
theorem w0_r24_7 : (iP1 P0 I_r24_7 T_r24).wf = true := by decide +kernel
theorem k0_r24_7 : check .leaf (iP1 P0 I_r24_7 T_r24) = true := by decide +kernel
theorem w1_r24_7 : (iP2 P0 I_r24_7 T_r24).wf = true := by decide +kernel
theorem k1_r24_7 : check .leaf (iP2 P0 I_r24_7 T_r24) = true := by decide +kernel
theorem w2_r24_7 : (iP3 P0 I_r24_7 T_r24).wf = true := by decide +kernel
theorem k2_r24_7 : check .leaf (iP3 P0 I_r24_7 T_r24) = true := by decide +kernel
theorem w3_r24_7 : (iP4 P0 I_r24_7 T_r24).wf = true := by decide +kernel
theorem k3_r24_7 : check .leaf (iP4 P0 I_r24_7 T_r24) = true := by decide +kernel
theorem bx_r24_7 {l Y x w1 w2 : ℝ} (M : MsgOk T_r24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r24_7.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r24_7.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r24 l Y x w1 w2 :=
  int_sound ok_r24_7 w0_r24_7 w1_r24_7 w2_r24_7 w3_r24_7 k0_r24_7 k1_r24_7 k2_r24_7 k3_r24_7 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r24_8 : Iv := ⟨(3/4), (1), (64579/100000), (47967/50000), (40741/50000), (28769/100000), (0), (0), (1)⟩
theorem ok_r24_8 : okI P0 I_r24_8 = true := by decide +kernel
theorem w0_r24_8 : (iP1 P0 I_r24_8 T_r24).wf = true := by decide +kernel
theorem k0_r24_8 : check .leaf (iP1 P0 I_r24_8 T_r24) = true := by decide +kernel
theorem w1_r24_8 : (iP2 P0 I_r24_8 T_r24).wf = true := by decide +kernel
theorem k1_r24_8 : check .leaf (iP2 P0 I_r24_8 T_r24) = true := by decide +kernel
theorem w2_r24_8 : (iP3 P0 I_r24_8 T_r24).wf = true := by decide +kernel
theorem k2_r24_8 : check .leaf (iP3 P0 I_r24_8 T_r24) = true := by decide +kernel
theorem w3_r24_8 : (iP4 P0 I_r24_8 T_r24).wf = true := by decide +kernel
theorem k3_r24_8 : check .leaf (iP4 P0 I_r24_8 T_r24) = true := by decide +kernel
theorem bx_r24_8 {l Y x w1 w2 : ℝ} (M : MsgOk T_r24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r24_8.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r24_8.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r24 l Y x w1 w2 :=
  int_sound ok_r24_8 w0_r24_8 w1_r24_8 w2_r24_8 w3_r24_8 k0_r24_8 k1_r24_8 k2_r24_8 k3_r24_8 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_0 : Iv := ⟨(0), (1/128), (0), (1249/100000), (157/25000), (0), (121301/25000), (242601/50000), (1)⟩
theorem ok_a34_0 : okT P0 I_a34_0 = true := by decide +kernel
theorem w0_a34_0 : (tP1 P0 I_a34_0 T_a34).wf = true := by decide +kernel
theorem k0_a34_0 : check .leaf (tP1 P0 I_a34_0 T_a34) = true := by decide +kernel
theorem w1_a34_0 : (tP2 P0 I_a34_0 T_a34).wf = true := by decide +kernel
theorem k1_a34_0 : check .leaf (tP2 P0 I_a34_0 T_a34) = true := by decide +kernel
theorem w2_a34_0 : (tP3 P0 I_a34_0 T_a34).wf = true := by decide +kernel
theorem k2_a34_0 : check .leaf (tP3 P0 I_a34_0 T_a34) = true := by decide +kernel
theorem w3_a34_0 : (tP4 P0 I_a34_0 T_a34).wf = true := by decide +kernel
theorem k3_a34_0 : check .leaf (tP4 P0 I_a34_0 T_a34) = true := by decide +kernel
theorem bx_a34_0 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he1 : Real.exp (-Y) ≤ (I_a34_0.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  tail_sound ok_a34_0 w0_a34_0 w1_a34_0 w2_a34_0 w3_a34_0 k0_a34_0 k1_a34_0 k2_a34_0 k3_a34_0 M lo hi Y0 he1 x0 x1 hr
def I_a34_1 : Iv := ⟨(1/128), (1/64), (47/5000), (621/25000), (429/25000), (121301/25000), (415889/100000), (27791/6250), (3/256)⟩
theorem ok_a34_1 : okI P0 I_a34_1 = true := by decide +kernel
theorem w0_a34_1 : (iP1 P0 I_a34_1 T_a34).wf = true := by decide +kernel
theorem k0_a34_1 : check .leaf (iP1 P0 I_a34_1 T_a34) = true := by decide +kernel
theorem w1_a34_1 : (iP2 P0 I_a34_1 T_a34).wf = true := by decide +kernel
theorem k1_a34_1 : check .leaf (iP2 P0 I_a34_1 T_a34) = true := by decide +kernel
theorem w2_a34_1 : (iP3 P0 I_a34_1 T_a34).wf = true := by decide +kernel
theorem k2_a34_1 : check .leaf (iP3 P0 I_a34_1 T_a34) = true := by decide +kernel
theorem w3_a34_1 : (iP4 P0 I_a34_1 T_a34).wf = true := by decide +kernel
theorem k3_a34_1 : check .leaf (iP4 P0 I_a34_1 T_a34) = true := by decide +kernel
theorem bx_a34_1 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_1.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_1.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_1 w0_a34_1 w1_a34_1 w2_a34_1 w3_a34_1 k0_a34_1 k1_a34_1 k2_a34_1 k3_a34_1 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_2 : Iv := ⟨(1/64), (1/32), (117/6250), (1227/25000), (3403/100000), (415889/100000), (173287/50000), (375341/100000), (3/128)⟩
theorem ok_a34_2 : okI P0 I_a34_2 = true := by decide +kernel
theorem w0_a34_2 : (iP1 P0 I_a34_2 T_a34).wf = true := by decide +kernel
theorem k0_a34_2 : check .leaf (iP1 P0 I_a34_2 T_a34) = true := by decide +kernel
theorem w1_a34_2 : (iP2 P0 I_a34_2 T_a34).wf = true := by decide +kernel
theorem k1_a34_2 : check .leaf (iP2 P0 I_a34_2 T_a34) = true := by decide +kernel
theorem w2_a34_2 : (iP3 P0 I_a34_2 T_a34).wf = true := by decide +kernel
theorem k2_a34_2 : check .leaf (iP3 P0 I_a34_2 T_a34) = true := by decide +kernel
theorem w3_a34_2 : (iP4 P0 I_a34_2 T_a34).wf = true := by decide +kernel
theorem k3_a34_2 : check .leaf (iP4 P0 I_a34_2 T_a34) = true := by decide +kernel
theorem bx_a34_2 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_2.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_2.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_2 w0_a34_2 w1_a34_2 w2_a34_2 w3_a34_2 k0_a34_2 k1_a34_2 k2_a34_2 k3_a34_2 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_3 : Iv := ⟨(1/32), (1/16), (3711/100000), (9587/100000), (3347/50000), (173287/50000), (13863/5000), (153013/50000), (3/64)⟩
theorem ok_a34_3 : okI P0 I_a34_3 = true := by decide +kernel
theorem w0_a34_3 : (iP1 P0 I_a34_3 T_a34).wf = true := by decide +kernel
theorem k0_a34_3 : check (.cut 2 .leaf .leaf) (iP1 P0 I_a34_3 T_a34) = true := by decide +kernel
theorem w1_a34_3 : (iP2 P0 I_a34_3 T_a34).wf = true := by decide +kernel
theorem k1_a34_3 : check (.cut 2 .leaf .leaf) (iP2 P0 I_a34_3 T_a34) = true := by decide +kernel
theorem w2_a34_3 : (iP3 P0 I_a34_3 T_a34).wf = true := by decide +kernel
theorem k2_a34_3 : check .leaf (iP3 P0 I_a34_3 T_a34) = true := by decide +kernel
theorem w3_a34_3 : (iP4 P0 I_a34_3 T_a34).wf = true := by decide +kernel
theorem k3_a34_3 : check .leaf (iP4 P0 I_a34_3 T_a34) = true := by decide +kernel
theorem bx_a34_3 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_3.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_3.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_3 w0_a34_3 w1_a34_3 w2_a34_3 w3_a34_3 k0_a34_3 k1_a34_3 k2_a34_3 k3_a34_3 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_4 : Iv := ⟨(1/16), (3/32), (7289/100000), (14057/100000), (2683/25000), (13863/5000), (236713/100000), (7967/3125), (5/64)⟩
theorem ok_a34_4 : okI P0 I_a34_4 = true := by decide +kernel
theorem w0_a34_4 : (iP1 P0 I_a34_4 T_a34).wf = true := by decide +kernel
theorem k0_a34_4 : check (.cut 2 .leaf .leaf) (iP1 P0 I_a34_4 T_a34) = true := by decide +kernel
theorem w1_a34_4 : (iP2 P0 I_a34_4 T_a34).wf = true := by decide +kernel
theorem k1_a34_4 : check (.cut 2 .leaf .leaf) (iP2 P0 I_a34_4 T_a34) = true := by decide +kernel
theorem w2_a34_4 : (iP3 P0 I_a34_4 T_a34).wf = true := by decide +kernel
theorem k2_a34_4 : check (.cut 2 .leaf .leaf) (iP3 P0 I_a34_4 T_a34) = true := by decide +kernel
theorem w3_a34_4 : (iP4 P0 I_a34_4 T_a34).wf = true := by decide +kernel
theorem k3_a34_4 : check (.cut 2 .leaf .leaf) (iP4 P0 I_a34_4 T_a34) = true := by decide +kernel
theorem bx_a34_4 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_4.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_4.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_4 w0_a34_4 w1_a34_4 w2_a34_4 w3_a34_4 k0_a34_4 k1_a34_4 k2_a34_4 k3_a34_4 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_5 : Iv := ⟨(3/32), (1/8), (2149/20000), (573/3125), (14613/100000), (236713/100000), (41589/20000), (221297/100000), (7/64)⟩
theorem ok_a34_5 : okI P0 I_a34_5 = true := by decide +kernel
theorem w0_a34_5 : (iP1 P0 I_a34_5 T_a34).wf = true := by decide +kernel
theorem k0_a34_5 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_a34_5 T_a34) = true := by decide +kernel
theorem w1_a34_5 : (iP2 P0 I_a34_5 T_a34).wf = true := by decide +kernel
theorem k1_a34_5 : check (.cut 2 .leaf .leaf) (iP2 P0 I_a34_5 T_a34) = true := by decide +kernel
theorem w2_a34_5 : (iP3 P0 I_a34_5 T_a34).wf = true := by decide +kernel
theorem k2_a34_5 : check (.cut 2 .leaf .leaf) (iP3 P0 I_a34_5 T_a34) = true := by decide +kernel
theorem w3_a34_5 : (iP4 P0 I_a34_5 T_a34).wf = true := by decide +kernel
theorem k3_a34_5 : check (.cut 2 .leaf .leaf) (iP4 P0 I_a34_5 T_a34) = true := by decide +kernel
theorem bx_a34_5 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_5.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_5.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_5 w0_a34_5 w1_a34_5 w2_a34_5 w3_a34_5 k0_a34_5 k1_a34_5 k2_a34_5 k3_a34_5 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_6 : Iv := ⟨(1/8), (5/32), (3521/25000), (22439/100000), (367/2000), (41589/20000), (18563/10000), (39233/20000), (9/64)⟩
theorem ok_a34_6 : okI P0 I_a34_6 = true := by decide +kernel
theorem w0_a34_6 : (iP1 P0 I_a34_6 T_a34).wf = true := by decide +kernel
theorem k0_a34_6 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_a34_6 T_a34) = true := by decide +kernel
theorem w1_a34_6 : (iP2 P0 I_a34_6 T_a34).wf = true := by decide +kernel
theorem k1_a34_6 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P0 I_a34_6 T_a34) = true := by decide +kernel
theorem w2_a34_6 : (iP3 P0 I_a34_6 T_a34).wf = true := by decide +kernel
theorem k2_a34_6 : check (.cut 2 .leaf .leaf) (iP3 P0 I_a34_6 T_a34) = true := by decide +kernel
theorem w3_a34_6 : (iP4 P0 I_a34_6 T_a34).wf = true := by decide +kernel
theorem k3_a34_6 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P0 I_a34_6 T_a34) = true := by decide +kernel
theorem bx_a34_6 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_6.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_6.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_6 w0_a34_6 w1_a34_6 w2_a34_6 w3_a34_6 k0_a34_6 k1_a34_6 k2_a34_6 k3_a34_6 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_7 : Iv := ⟨(5/32), (3/16), (4329/25000), (1319/5000), (686/3125), (18563/10000), (83699/50000), (88049/50000), (11/64)⟩
theorem ok_a34_7 : okI P0 I_a34_7 = true := by decide +kernel
theorem w0_a34_7 : (iP1 P0 I_a34_7 T_a34).wf = true := by decide +kernel
theorem k0_a34_7 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_a34_7 T_a34) = true := by decide +kernel
theorem w1_a34_7 : (iP2 P0 I_a34_7 T_a34).wf = true := by decide +kernel
theorem k1_a34_7 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P0 I_a34_7 T_a34) = true := by decide +kernel
theorem w2_a34_7 : (iP3 P0 I_a34_7 T_a34).wf = true := by decide +kernel
theorem k2_a34_7 : check (.cut 2 .leaf .leaf) (iP3 P0 I_a34_7 T_a34) = true := by decide +kernel
theorem w3_a34_7 : (iP4 P0 I_a34_7 T_a34).wf = true := by decide +kernel
theorem k3_a34_7 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P0 I_a34_7 T_a34) = true := by decide +kernel
theorem bx_a34_7 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_7.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_7.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_7 w0_a34_7 w1_a34_7 w2_a34_7 w3_a34_7 k0_a34_7 k1_a34_7 k2_a34_7 k3_a34_7 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_8 : Iv := ⟨(3/16), (1/4), (10223/50000), (1353/4000), (27361/100000), (83699/50000), (13863/10000), (75991/50000), (7/32)⟩
theorem ok_a34_8 : okI P0 I_a34_8 = true := by decide +kernel
theorem w0_a34_8 : (iP1 P0 I_a34_8 T_a34).wf = true := by decide +kernel
theorem k0_a34_8 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_a34_8 T_a34) = true := by decide +kernel
theorem w1_a34_8 : (iP2 P0 I_a34_8 T_a34).wf = true := by decide +kernel
theorem k1_a34_8 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P0 I_a34_8 T_a34) = true := by decide +kernel
theorem w2_a34_8 : (iP3 P0 I_a34_8 T_a34).wf = true := by decide +kernel
theorem k2_a34_8 : check (.cut 2 .leaf .leaf) (iP3 P0 I_a34_8 T_a34) = true := by decide +kernel
theorem w3_a34_8 : (iP4 P0 I_a34_8 T_a34).wf = true := by decide +kernel
theorem k3_a34_8 : check (.cut 2 .leaf .leaf) (iP4 P0 I_a34_8 T_a34) = true := by decide +kernel
theorem bx_a34_8 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_8.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_8.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_8 w0_a34_8 w1_a34_8 w2_a34_8 w3_a34_8 k0_a34_8 k1_a34_8 k2_a34_8 k3_a34_8 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_9 : Iv := ⟨(1/4), (3/8), (6607/25000), (23617/50000), (9343/25000), (13863/10000), (24521/25000), (58157/50000), (5/16)⟩
theorem ok_a34_9 : okI P0 I_a34_9 = true := by decide +kernel
theorem w0_a34_9 : (iP1 P0 I_a34_9 T_a34).wf = true := by decide +kernel
theorem k0_a34_9 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_a34_9 T_a34) = true := by decide +kernel
theorem w1_a34_9 : (iP2 P0 I_a34_9 T_a34).wf = true := by decide +kernel
theorem k1_a34_9 : check (.cut 2 .leaf .leaf) (iP2 P0 I_a34_9 T_a34) = true := by decide +kernel
theorem w2_a34_9 : (iP3 P0 I_a34_9 T_a34).wf = true := by decide +kernel
theorem k2_a34_9 : check .leaf (iP3 P0 I_a34_9 T_a34) = true := by decide +kernel
theorem w3_a34_9 : (iP4 P0 I_a34_9 T_a34).wf = true := by decide +kernel
theorem k3_a34_9 : check (.cut 2 .leaf .leaf) (iP4 P0 I_a34_9 T_a34) = true := by decide +kernel
theorem bx_a34_9 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_9.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_9.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_9 w0_a34_9 w1_a34_9 w2_a34_9 w3_a34_9 k0_a34_9 k1_a34_9 k2_a34_9 k3_a34_9 M lo hi Y0 he0 he1 x0 x1 hr hw
end FPL.Disp.Mixed.Low
