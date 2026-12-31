import FPL.Disp.Mixed.Data

/-!
# 5.6(b) (computation) on [1.61, 2.51], part 029

Kernel checks of cells of the certificate of `FPL/Disp/Mixed/Window.lean`: on each cell four polynomials are positive.

S is claimed, not established.
-/

namespace FPL.Disp.Mixed.Window
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
def I_c24_6 : Iv := ⟨(1/16), (5/64), (9587/100000), (3581/20000), (6917/50000), (13863/5000), (50989/20000), (6637/2500), (9/128)⟩
theorem ok_c24_6 : okI P0 I_c24_6 = true := by decide +kernel
theorem w0_c24_6 : (iP1 P0 I_c24_6 T_c24).wf = true := by decide +kernel
theorem k0_c24_6 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_c24_6 T_c24) = true := by decide +kernel
theorem w1_c24_6 : (iP2 P0 I_c24_6 T_c24).wf = true := by decide +kernel
theorem k1_c24_6 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P0 I_c24_6 T_c24) = true := by decide +kernel
theorem w2_c24_6 : (iP3 P0 I_c24_6 T_c24).wf = true := by decide +kernel
theorem k2_c24_6 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P0 I_c24_6 T_c24) = true := by decide +kernel
theorem w3_c24_6 : (iP4 P0 I_c24_6 T_c24).wf = true := by decide +kernel
theorem k3_c24_6 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P0 I_c24_6 T_c24) = true := by decide +kernel
theorem bx_c24_6 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_6.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_6.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_6 w0_c24_6 w1_c24_6 w2_c24_6 w3_c24_6 k0_c24_6 k1_c24_6 k2_c24_6 k3_c24_6 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_7 : Iv := ⟨(5/64), (11/128), (11847/100000), (4883/25000), (3941/25000), (50989/20000), (122707/50000), (50013/20000), (21/256)⟩
theorem ok_c24_7 : okI P0 I_c24_7 = true := by decide +kernel
theorem w0_c24_7 : (iP1 P0 I_c24_7 T_c24).wf = true := by decide +kernel
theorem k0_c24_7 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_c24_7 T_c24) = true := by decide +kernel
theorem w1_c24_7 : (iP2 P0 I_c24_7 T_c24).wf = true := by decide +kernel
theorem k1_c24_7 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P0 I_c24_7 T_c24) = true := by decide +kernel
theorem w2_c24_7 : (iP3 P0 I_c24_7 T_c24).wf = true := by decide +kernel
theorem k2_c24_7 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P0 I_c24_7 T_c24) = true := by decide +kernel
theorem w3_c24_7 : (iP4 P0 I_c24_7 T_c24).wf = true := by decide +kernel
theorem k3_c24_7 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP4 P0 I_c24_7 T_c24) = true := by decide +kernel
theorem bx_c24_7 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_7.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_7.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_7 w0_c24_7 w1_c24_7 w2_c24_7 w3_c24_7 k0_c24_7 k1_c24_7 k2_c24_7 k3_c24_7 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_8 : Iv := ⟨(11/128), (3/32), (6479/50000), (5283/25000), (1713/10000), (122707/50000), (236713/100000), (30121/12500), (23/256)⟩
theorem ok_c24_8 : okI P0 I_c24_8 = true := by decide +kernel
theorem w0_c24_8 : (iP1 P0 I_c24_8 T_c24).wf = true := by decide +kernel
theorem k0_c24_8 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_c24_8 T_c24) = true := by decide +kernel
theorem w1_c24_8 : (iP2 P0 I_c24_8 T_c24).wf = true := by decide +kernel
theorem k1_c24_8 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P0 I_c24_8 T_c24) = true := by decide +kernel
theorem w2_c24_8 : (iP3 P0 I_c24_8 T_c24).wf = true := by decide +kernel
theorem k2_c24_8 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P0 I_c24_8 T_c24) = true := by decide +kernel
theorem w3_c24_8 : (iP4 P0 I_c24_8 T_c24).wf = true := by decide +kernel
theorem k3_c24_8 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 1 .leaf .leaf) .leaf))) .leaf) (iP4 P0 I_c24_8 T_c24) = true := by decide +kernel
theorem bx_c24_8 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_8.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_8.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_8 w0_c24_8 w1_c24_8 w2_c24_8 w3_c24_8 k0_c24_8 k1_c24_8 k2_c24_8 k3_c24_8 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_9 : Iv := ⟨(3/32), (7/64), (14057/100000), (20319/100000), (8619/50000), (236713/100000), (110649/50000), (228707/100000), (13/128)⟩
theorem ok_c24_9 : okI P1 I_c24_9 = true := by decide +kernel
theorem w0_c24_9 : (iP1 P1 I_c24_9 T_c24).wf = true := by decide +kernel
theorem k0_c24_9 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P1 I_c24_9 T_c24) = true := by decide +kernel
theorem w1_c24_9 : (iP2 P1 I_c24_9 T_c24).wf = true := by decide +kernel
theorem k1_c24_9 : check (.cut 2 .leaf .leaf) (iP2 P1 I_c24_9 T_c24) = true := by decide +kernel
theorem w2_c24_9 : (iP3 P1 I_c24_9 T_c24).wf = true := by decide +kernel
theorem k2_c24_9 : check (.cut 2 .leaf .leaf) (iP3 P1 I_c24_9 T_c24) = true := by decide +kernel
theorem w3_c24_9 : (iP4 P1 I_c24_9 T_c24).wf = true := by decide +kernel
theorem k3_c24_9 : check (.cut 2 .leaf .leaf) (iP4 P1 I_c24_9 T_c24) = true := by decide +kernel
theorem bx_c24_9 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_9.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_9.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_9 w0_c24_9 w1_c24_9 w2_c24_9 w3_c24_9 k0_c24_9 k1_c24_9 k2_c24_9 k3_c24_9 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_10 : Iv := ⟨(3/32), (13/128), (17657/100000), (22707/100000), (4043/20000), (236713/100000), (228709/100000), (232629/100000), (25/256)⟩
theorem ok_c24_10 : okI P2 I_c24_10 = true := by decide +kernel
theorem w0_c24_10 : (iP1 P2 I_c24_10 T_c24).wf = true := by decide +kernel
theorem k0_c24_10 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_c24_10 T_c24) = true := by decide +kernel
theorem w1_c24_10 : (iP2 P2 I_c24_10 T_c24).wf = true := by decide +kernel
theorem k1_c24_10 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_c24_10 T_c24) = true := by decide +kernel
theorem w2_c24_10 : (iP3 P2 I_c24_10 T_c24).wf = true := by decide +kernel
theorem k2_c24_10 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P2 I_c24_10 T_c24) = true := by decide +kernel
theorem w3_c24_10 : (iP4 P2 I_c24_10 T_c24).wf = true := by decide +kernel
theorem k3_c24_10 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP4 P2 I_c24_10 T_c24) = true := by decide +kernel
theorem bx_c24_10 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_10.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_10.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_10 w0_c24_10 w1_c24_10 w2_c24_10 w3_c24_10 k0_c24_10 k1_c24_10 k2_c24_10 k3_c24_10 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_11 : Iv := ⟨(13/128), (7/64), (18997/100000), (24257/100000), (21663/100000), (228709/100000), (110649/50000), (224933/100000), (27/256)⟩
theorem ok_c24_11 : okI P2 I_c24_11 = true := by decide +kernel
theorem w0_c24_11 : (iP1 P2 I_c24_11 T_c24).wf = true := by decide +kernel
theorem k0_c24_11 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_c24_11 T_c24) = true := by decide +kernel
theorem w1_c24_11 : (iP2 P2 I_c24_11 T_c24).wf = true := by decide +kernel
theorem k1_c24_11 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_c24_11 T_c24) = true := by decide +kernel
theorem w2_c24_11 : (iP3 P2 I_c24_11 T_c24).wf = true := by decide +kernel
theorem k2_c24_11 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P2 I_c24_11 T_c24) = true := by decide +kernel
theorem w3_c24_11 : (iP4 P2 I_c24_11 T_c24).wf = true := by decide +kernel
theorem k3_c24_11 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P2 I_c24_11 T_c24) = true := by decide +kernel
theorem bx_c24_11 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_11.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_11.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_11 w0_c24_11 w1_c24_11 w2_c24_11 w3_c24_11 k0_c24_11 k1_c24_11 k2_c24_11 k3_c24_11 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_12 : Iv := ⟨(7/64), (15/128), (16219/100000), (2703/12500), (18959/100000), (110649/50000), (214399/100000), (217787/100000), (29/256)⟩
theorem ok_c24_12 : okI P1 I_c24_12 = true := by decide +kernel
theorem w0_c24_12 : (iP1 P1 I_c24_12 T_c24).wf = true := by decide +kernel
theorem k0_c24_12 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P1 I_c24_12 T_c24) = true := by decide +kernel
theorem w1_c24_12 : (iP2 P1 I_c24_12 T_c24).wf = true := by decide +kernel
theorem k1_c24_12 : check (.cut 2 .leaf .leaf) (iP2 P1 I_c24_12 T_c24) = true := by decide +kernel
theorem w2_c24_12 : (iP3 P1 I_c24_12 T_c24).wf = true := by decide +kernel
theorem k2_c24_12 : check (.cut 2 .leaf .leaf) (iP3 P1 I_c24_12 T_c24) = true := by decide +kernel
theorem w3_c24_12 : (iP4 P1 I_c24_12 T_c24).wf = true := by decide +kernel
theorem k3_c24_12 : check (.cut 2 .leaf .leaf) (iP4 P1 I_c24_12 T_c24) = true := by decide +kernel
theorem bx_c24_12 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_12.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_12.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_12 w0_c24_12 w1_c24_12 w2_c24_12 w3_c24_12 k0_c24_12 k1_c24_12 k2_c24_12 k3_c24_12 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_13 : Iv := ⟨(15/128), (1/8), (17283/100000), (716/3125), (10069/50000), (214399/100000), (41589/20000), (105559/50000), (31/256)⟩
theorem ok_c24_13 : okI P1 I_c24_13 = true := by decide +kernel
theorem w0_c24_13 : (iP1 P1 I_c24_13 T_c24).wf = true := by decide +kernel
theorem k0_c24_13 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P1 I_c24_13 T_c24) = true := by decide +kernel
theorem w1_c24_13 : (iP2 P1 I_c24_13 T_c24).wf = true := by decide +kernel
theorem k1_c24_13 : check (.cut 2 .leaf .leaf) (iP2 P1 I_c24_13 T_c24) = true := by decide +kernel
theorem w2_c24_13 : (iP3 P1 I_c24_13 T_c24).wf = true := by decide +kernel
theorem k2_c24_13 : check (.cut 2 .leaf .leaf) (iP3 P1 I_c24_13 T_c24) = true := by decide +kernel
theorem w3_c24_13 : (iP4 P1 I_c24_13 T_c24).wf = true := by decide +kernel
theorem k3_c24_13 : check (.cut 2 .leaf .leaf) (iP4 P1 I_c24_13 T_c24) = true := by decide +kernel
theorem bx_c24_13 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_13.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_13.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_13 w0_c24_13 w1_c24_13 w2_c24_13 w3_c24_13 k0_c24_13 k1_c24_13 k2_c24_13 k3_c24_13 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_14 : Iv := ⟨(7/64), (1/8), (20319/100000), (3411/12500), (4773/20000), (110649/50000), (41589/20000), (214397/100000), (15/128)⟩
theorem ok_c24_14 : okI P2 I_c24_14 = true := by decide +kernel
theorem w0_c24_14 : (iP1 P2 I_c24_14 T_c24).wf = true := by decide +kernel
theorem k0_c24_14 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_c24_14 T_c24) = true := by decide +kernel
theorem w1_c24_14 : (iP2 P2 I_c24_14 T_c24).wf = true := by decide +kernel
theorem k1_c24_14 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_c24_14 T_c24) = true := by decide +kernel
theorem w2_c24_14 : (iP3 P2 I_c24_14 T_c24).wf = true := by decide +kernel
theorem k2_c24_14 : check (.cut 2 (.cut 2 .leaf (.cut 1 .leaf .leaf)) (.cut 2 .leaf .leaf)) (iP3 P2 I_c24_14 T_c24) = true := by decide +kernel
theorem w3_c24_14 : (iP4 P2 I_c24_14 T_c24).wf = true := by decide +kernel
theorem k3_c24_14 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (.cut 2 .leaf .leaf)) (iP4 P2 I_c24_14 T_c24) = true := by decide +kernel
theorem bx_c24_14 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_14.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_14.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_14 w0_c24_14 w1_c24_14 w2_c24_14 w3_c24_14 k0_c24_14 k1_c24_14 k2_c24_14 k3_c24_14 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_15 : Iv := ⟨(1/8), (9/64), (573/3125), (25439/100000), (686/3125), (41589/20000), (196167/100000), (201881/100000), (17/128)⟩
theorem ok_c24_15 : okI P1 I_c24_15 = true := by decide +kernel
theorem w0_c24_15 : (iP1 P1 I_c24_15 T_c24).wf = true := by decide +kernel
theorem k0_c24_15 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P1 I_c24_15 T_c24) = true := by decide +kernel
theorem w1_c24_15 : (iP2 P1 I_c24_15 T_c24).wf = true := by decide +kernel
theorem k1_c24_15 : check (.cut 2 .leaf .leaf) (iP2 P1 I_c24_15 T_c24) = true := by decide +kernel
theorem w2_c24_15 : (iP3 P1 I_c24_15 T_c24).wf = true := by decide +kernel
theorem k2_c24_15 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P1 I_c24_15 T_c24) = true := by decide +kernel
theorem w3_c24_15 : (iP4 P1 I_c24_15 T_c24).wf = true := by decide +kernel
theorem k3_c24_15 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P1 I_c24_15 T_c24) = true := by decide +kernel
theorem bx_c24_15 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_15.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_15.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_15 w0_c24_15 w1_c24_15 w2_c24_15 w3_c24_15 k0_c24_15 k1_c24_15 k2_c24_15 k3_c24_15 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_16 : Iv := ⟨(9/64), (5/32), (2551/12500), (872/3125), (6057/25000), (196167/100000), (18563/10000), (95379/50000), (19/128)⟩
theorem ok_c24_16 : okI P1 I_c24_16 = true := by decide +kernel
theorem w0_c24_16 : (iP1 P1 I_c24_16 T_c24).wf = true := by decide +kernel
theorem k0_c24_16 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P1 I_c24_16 T_c24) = true := by decide +kernel
theorem w1_c24_16 : (iP2 P1 I_c24_16 T_c24).wf = true := by decide +kernel
theorem k1_c24_16 : check (.cut 2 .leaf .leaf) (iP2 P1 I_c24_16 T_c24) = true := by decide +kernel
theorem w2_c24_16 : (iP3 P1 I_c24_16 T_c24).wf = true := by decide +kernel
theorem k2_c24_16 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P1 I_c24_16 T_c24) = true := by decide +kernel
theorem w3_c24_16 : (iP4 P1 I_c24_16 T_c24).wf = true := by decide +kernel
theorem k3_c24_16 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 1 .leaf .leaf) .leaf))) (iP4 P1 I_c24_16 T_c24) = true := by decide +kernel
theorem bx_c24_16 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_16.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_16.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_16 w0_c24_16 w1_c24_16 w2_c24_16 w3_c24_16 k0_c24_16 k1_c24_16 k2_c24_16 k3_c24_16 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_17 : Iv := ⟨(1/8), (9/64), (716/3125), (30229/100000), (26639/100000), (41589/20000), (196167/100000), (201881/100000), (17/128)⟩
theorem ok_c24_17 : okI P2 I_c24_17 = true := by decide +kernel
theorem w0_c24_17 : (iP1 P2 I_c24_17 T_c24).wf = true := by decide +kernel
theorem k0_c24_17 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_c24_17 T_c24) = true := by decide +kernel
theorem w1_c24_17 : (iP2 P2 I_c24_17 T_c24).wf = true := by decide +kernel
theorem k1_c24_17 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_c24_17 T_c24) = true := by decide +kernel
theorem w2_c24_17 : (iP3 P2 I_c24_17 T_c24).wf = true := by decide +kernel
theorem k2_c24_17 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf .leaf)) (iP3 P2 I_c24_17 T_c24) = true := by decide +kernel
theorem w3_c24_17 : (iP4 P2 I_c24_17 T_c24).wf = true := by decide +kernel
theorem k3_c24_17 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP4 P2 I_c24_17 T_c24) = true := by decide +kernel
theorem bx_c24_17 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_17.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_17.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_17 w0_c24_17 w1_c24_17 w2_c24_17 w3_c24_17 k0_c24_17 k1_c24_17 k2_c24_17 k3_c24_17 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_18 : Iv := ⟨(9/64), (5/32), (25439/100000), (33087/100000), (14669/50000), (196167/100000), (18563/10000), (95379/50000), (19/128)⟩
theorem ok_c24_18 : okI P2 I_c24_18 = true := by decide +kernel
theorem w0_c24_18 : (iP1 P2 I_c24_18 T_c24).wf = true := by decide +kernel
theorem k0_c24_18 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_c24_18 T_c24) = true := by decide +kernel
theorem w1_c24_18 : (iP2 P2 I_c24_18 T_c24).wf = true := by decide +kernel
theorem k1_c24_18 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_c24_18 T_c24) = true := by decide +kernel
theorem w2_c24_18 : (iP3 P2 I_c24_18 T_c24).wf = true := by decide +kernel
theorem k2_c24_18 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP3 P2 I_c24_18 T_c24) = true := by decide +kernel
theorem w3_c24_18 : (iP4 P2 I_c24_18 T_c24).wf = true := by decide +kernel
theorem k3_c24_18 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P2 I_c24_18 T_c24) = true := by decide +kernel
theorem bx_c24_18 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_18.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_18.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_18 w0_c24_18 w1_c24_18 w2_c24_18 w3_c24_18 k0_c24_18 k1_c24_18 k2_c24_18 k3_c24_18 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_19 : Iv := ⟨(5/32), (11/64), (22439/100000), (27413/100000), (12479/50000), (18563/10000), (176099/100000), (723/400), (21/128)⟩
theorem ok_c24_19 : okI P5 I_c24_19 = true := by decide +kernel
theorem w0_c24_19 : (iP1 P5 I_c24_19 T_c24).wf = true := by decide +kernel
theorem k0_c24_19 : check (.cut 2 .leaf .leaf) (iP1 P5 I_c24_19 T_c24) = true := by decide +kernel
theorem w1_c24_19 : (iP2 P5 I_c24_19 T_c24).wf = true := by decide +kernel
theorem k1_c24_19 : check (.cut 2 .leaf .leaf) (iP2 P5 I_c24_19 T_c24) = true := by decide +kernel
theorem w2_c24_19 : (iP3 P5 I_c24_19 T_c24).wf = true := by decide +kernel
theorem k2_c24_19 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P5 I_c24_19 T_c24) = true := by decide +kernel
theorem w3_c24_19 : (iP4 P5 I_c24_19 T_c24).wf = true := by decide +kernel
theorem k3_c24_19 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP4 P5 I_c24_19 T_c24) = true := by decide +kernel
theorem bx_c24_19 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_19.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_19.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_19 w0_c24_19 w1_c24_19 w2_c24_19 w3_c24_19 k0_c24_19 k1_c24_19 k2_c24_19 k3_c24_19 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_20 : Iv := ⟨(5/32), (11/64), (25209/100000), (3031/10000), (27793/100000), (18563/10000), (176099/100000), (723/400), (21/128)⟩
theorem ok_c24_20 : okI P6 I_c24_20 = true := by decide +kernel
theorem w0_c24_20 : (iP1 P6 I_c24_20 T_c24).wf = true := by decide +kernel
theorem k0_c24_20 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P6 I_c24_20 T_c24) = true := by decide +kernel
theorem w1_c24_20 : (iP2 P6 I_c24_20 T_c24).wf = true := by decide +kernel
theorem k1_c24_20 : check (.cut 2 .leaf .leaf) (iP2 P6 I_c24_20 T_c24) = true := by decide +kernel
theorem w2_c24_20 : (iP3 P6 I_c24_20 T_c24).wf = true := by decide +kernel
theorem k2_c24_20 : check (.cut 2 .leaf .leaf) (iP3 P6 I_c24_20 T_c24) = true := by decide +kernel
theorem w3_c24_20 : (iP4 P6 I_c24_20 T_c24).wf = true := by decide +kernel
theorem k3_c24_20 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P6 I_c24_20 T_c24) = true := by decide +kernel
theorem bx_c24_20 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_20.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_20.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_20 w0_c24_20 w1_c24_20 w2_c24_20 w3_c24_20 k0_c24_20 k1_c24_20 k2_c24_20 k3_c24_20 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_21 : Iv := ⟨(11/64), (3/16), (24429/100000), (29569/100000), (27033/100000), (176099/100000), (83699/50000), (171653/100000), (23/128)⟩
theorem ok_c24_21 : okI P5 I_c24_21 = true := by decide +kernel
theorem w0_c24_21 : (iP1 P5 I_c24_21 T_c24).wf = true := by decide +kernel
theorem k0_c24_21 : check (.cut 2 .leaf .leaf) (iP1 P5 I_c24_21 T_c24) = true := by decide +kernel
theorem w1_c24_21 : (iP2 P5 I_c24_21 T_c24).wf = true := by decide +kernel
theorem k1_c24_21 : check (.cut 2 .leaf .leaf) (iP2 P5 I_c24_21 T_c24) = true := by decide +kernel
theorem w2_c24_21 : (iP3 P5 I_c24_21 T_c24).wf = true := by decide +kernel
theorem k2_c24_21 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P5 I_c24_21 T_c24) = true := by decide +kernel
theorem w3_c24_21 : (iP4 P5 I_c24_21 T_c24).wf = true := by decide +kernel
theorem k3_c24_21 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP4 P5 I_c24_21 T_c24) = true := by decide +kernel
theorem bx_c24_21 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_21.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_21.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_21 w0_c24_21 w1_c24_21 w2_c24_21 w3_c24_21 k0_c24_21 k1_c24_21 k2_c24_21 k3_c24_21 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_22 : Iv := ⟨(11/64), (3/16), (27413/100000), (1633/5000), (3759/12500), (176099/100000), (83699/50000), (171653/100000), (23/128)⟩
theorem ok_c24_22 : okI P6 I_c24_22 = true := by decide +kernel
theorem w0_c24_22 : (iP1 P6 I_c24_22 T_c24).wf = true := by decide +kernel
theorem k0_c24_22 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P6 I_c24_22 T_c24) = true := by decide +kernel
theorem w1_c24_22 : (iP2 P6 I_c24_22 T_c24).wf = true := by decide +kernel
theorem k1_c24_22 : check (.cut 2 .leaf .leaf) (iP2 P6 I_c24_22 T_c24) = true := by decide +kernel
theorem w2_c24_22 : (iP3 P6 I_c24_22 T_c24).wf = true := by decide +kernel
theorem k2_c24_22 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P6 I_c24_22 T_c24) = true := by decide +kernel
theorem w3_c24_22 : (iP4 P6 I_c24_22 T_c24).wf = true := by decide +kernel
theorem k3_c24_22 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P6 I_c24_22 T_c24) = true := by decide +kernel
theorem bx_c24_22 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_22.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_22.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_22 w0_c24_22 w1_c24_22 w2_c24_22 w3_c24_22 k0_c24_22 k1_c24_22 k2_c24_22 k3_c24_22 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_23 : Iv := ⟨(5/32), (11/64), (872/3125), (16563/50000), (30551/100000), (18563/10000), (176099/100000), (723/400), (21/128)⟩
theorem ok_c24_23 : okI P3 I_c24_23 = true := by decide +kernel
theorem w0_c24_23 : (iP1 P3 I_c24_23 T_c24).wf = true := by decide +kernel
theorem k0_c24_23 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P3 I_c24_23 T_c24) = true := by decide +kernel
theorem w1_c24_23 : (iP2 P3 I_c24_23 T_c24).wf = true := by decide +kernel
theorem k1_c24_23 : check (.cut 2 .leaf .leaf) (iP2 P3 I_c24_23 T_c24) = true := by decide +kernel
theorem w2_c24_23 : (iP3 P3 I_c24_23 T_c24).wf = true := by decide +kernel
theorem k2_c24_23 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P3 I_c24_23 T_c24) = true := by decide +kernel
theorem w3_c24_23 : (iP4 P3 I_c24_23 T_c24).wf = true := by decide +kernel
theorem k3_c24_23 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P3 I_c24_23 T_c24) = true := by decide +kernel
theorem bx_c24_23 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_23.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_23.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_23 w0_c24_23 w1_c24_23 w2_c24_23 w3_c24_23 k0_c24_23 k1_c24_23 k2_c24_23 k3_c24_23 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_24 : Iv := ⟨(5/32), (11/64), (30529/100000), (7173/20000), (16617/50000), (18563/10000), (176099/100000), (723/400), (21/128)⟩
theorem ok_c24_24 : okI P4 I_c24_24 = true := by decide +kernel
theorem w0_c24_24 : (iP1 P4 I_c24_24 T_c24).wf = true := by decide +kernel
theorem k0_c24_24 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_c24_24 T_c24) = true := by decide +kernel
theorem w1_c24_24 : (iP2 P4 I_c24_24 T_c24).wf = true := by decide +kernel
theorem k1_c24_24 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P4 I_c24_24 T_c24) = true := by decide +kernel
theorem w2_c24_24 : (iP3 P4 I_c24_24 T_c24).wf = true := by decide +kernel
theorem k2_c24_24 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP3 P4 I_c24_24 T_c24) = true := by decide +kernel
theorem w3_c24_24 : (iP4 P4 I_c24_24 T_c24).wf = true := by decide +kernel
theorem k3_c24_24 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP4 P4 I_c24_24 T_c24) = true := by decide +kernel
theorem bx_c24_24 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_24.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_24.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_24 w0_c24_24 w1_c24_24 w2_c24_24 w3_c24_24 k0_c24_24 k1_c24_24 k2_c24_24 k3_c24_24 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_25 : Iv := ⟨(11/64), (3/16), (3031/10000), (4821/12500), (17263/50000), (176099/100000), (83699/50000), (171653/100000), (23/128)⟩
theorem ok_c24_25 : okI P2 I_c24_25 = true := by decide +kernel
theorem w0_c24_25 : (iP1 P2 I_c24_25 T_c24).wf = true := by decide +kernel
theorem k0_c24_25 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_c24_25 T_c24) = true := by decide +kernel
theorem w1_c24_25 : (iP2 P2 I_c24_25 T_c24).wf = true := by decide +kernel
theorem k1_c24_25 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_c24_25 T_c24) = true := by decide +kernel
theorem w2_c24_25 : (iP3 P2 I_c24_25 T_c24).wf = true := by decide +kernel
theorem k2_c24_25 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP3 P2 I_c24_25 T_c24) = true := by decide +kernel
theorem w3_c24_25 : (iP4 P2 I_c24_25 T_c24).wf = true := by decide +kernel
theorem k3_c24_25 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P2 I_c24_25 T_c24) = true := by decide +kernel
theorem bx_c24_25 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_25.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_25.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_25 w0_c24_25 w1_c24_25 w2_c24_25 w3_c24_25 k0_c24_25 k1_c24_25 k2_c24_25 k3_c24_25 M lo hi Y0 he0 he1 x0 x1 hr hw
end FPL.Disp.Mixed.Window
