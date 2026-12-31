import FPL.Disp.Mixed.Data

/-!
# 5.6(b) (computation) on [1.61, 2.51], part 022

Kernel checks of cells of the certificate of `FPL/Disp/Mixed/Window.lean`: on each cell four polynomials are positive.

S is claimed, not established.
-/

namespace FPL.Disp.Mixed.Window
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
def I_c21_14 : Iv := ⟨(11/32), (3/8), (22023/50000), (52361/100000), (12073/25000), (21357/20000), (24521/25000), (51169/50000), (23/64)⟩
theorem ok_c21_14 : okI P5 I_c21_14 = true := by decide +kernel
theorem w0_c21_14 : (iP1 P5 I_c21_14 T_c21).wf = true := by decide +kernel
theorem k0_c21_14 : check (.cut 2 .leaf .leaf) (iP1 P5 I_c21_14 T_c21) = true := by decide +kernel
theorem w1_c21_14 : (iP2 P5 I_c21_14 T_c21).wf = true := by decide +kernel
theorem k1_c21_14 : check .leaf (iP2 P5 I_c21_14 T_c21) = true := by decide +kernel
theorem w2_c21_14 : (iP3 P5 I_c21_14 T_c21).wf = true := by decide +kernel
theorem k2_c21_14 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P5 I_c21_14 T_c21) = true := by decide +kernel
theorem w3_c21_14 : (iP4 P5 I_c21_14 T_c21).wf = true := by decide +kernel
theorem k3_c21_14 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P5 I_c21_14 T_c21) = true := by decide +kernel
theorem bx_c21_14 {l Y x w1 w2 : ℝ} (M : MsgOk T_c21.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c21_14.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c21_14.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c21 l Y x w1 w2 :=
  int_sound ok_c21_14 w0_c21_14 w1_c21_14 w2_c21_14 w3_c21_14 k0_c21_14 k1_c21_14 k2_c21_14 k3_c21_14 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c21_15 : Iv := ⟨(5/16), (3/8), (22663/50000), (28619/50000), (51461/100000), (29079/25000), (24521/25000), (106783/100000), (11/32)⟩
theorem ok_c21_15 : okI P6 I_c21_15 = true := by decide +kernel
theorem w0_c21_15 : (iP1 P6 I_c21_15 T_c21).wf = true := by decide +kernel
theorem k0_c21_15 : check (.cut 2 .leaf .leaf) (iP1 P6 I_c21_15 T_c21) = true := by decide +kernel
theorem w1_c21_15 : (iP2 P6 I_c21_15 T_c21).wf = true := by decide +kernel
theorem k1_c21_15 : check (.cut 2 .leaf .leaf) (iP2 P6 I_c21_15 T_c21) = true := by decide +kernel
theorem w2_c21_15 : (iP3 P6 I_c21_15 T_c21).wf = true := by decide +kernel
theorem k2_c21_15 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP3 P6 I_c21_15 T_c21) = true := by decide +kernel
theorem w3_c21_15 : (iP4 P6 I_c21_15 T_c21).wf = true := by decide +kernel
theorem k3_c21_15 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P6 I_c21_15 T_c21) = true := by decide +kernel
theorem bx_c21_15 {l Y x w1 w2 : ℝ} (M : MsgOk T_c21.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c21_15.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c21_15.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c21 l Y x w1 w2 :=
  int_sound ok_c21_15 w0_c21_15 w1_c21_15 w2_c21_15 w3_c21_15 k0_c21_15 k1_c21_15 k2_c21_15 k3_c21_15 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c21_16 : Iv := ⟨(1/4), (9/32), (41541/100000), (53411/100000), (47653/100000), (13863/10000), (31713/25000), (66283/50000), (17/64)⟩
theorem ok_c21_16 : okI P2 I_c21_16 = true := by decide +kernel
theorem w0_c21_16 : (iP1 P2 I_c21_16 T_c21).wf = true := by decide +kernel
theorem k0_c21_16 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_c21_16 T_c21) = true := by decide +kernel
theorem w1_c21_16 : (iP2 P2 I_c21_16 T_c21).wf = true := by decide +kernel
theorem k1_c21_16 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_c21_16 T_c21) = true := by decide +kernel
theorem w2_c21_16 : (iP3 P2 I_c21_16 T_c21).wf = true := by decide +kernel
theorem k2_c21_16 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf .leaf)) (iP3 P2 I_c21_16 T_c21) = true := by decide +kernel
theorem w3_c21_16 : (iP4 P2 I_c21_16 T_c21).wf = true := by decide +kernel
theorem k3_c21_16 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf .leaf)) (iP4 P2 I_c21_16 T_c21) = true := by decide +kernel
theorem bx_c21_16 {l Y x w1 w2 : ℝ} (M : MsgOk T_c21.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c21_16.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c21_16.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c21 l Y x w1 w2 :=
  int_sound ok_c21_16 w0_c21_16 w1_c21_16 w2_c21_16 w3_c21_16 k0_c21_16 k1_c21_16 k2_c21_16 k3_c21_16 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c21_17 : Iv := ⟨(9/32), (5/16), (22851/50000), (26943/50000), (49879/100000), (31713/25000), (29079/25000), (30361/25000), (19/64)⟩
theorem ok_c21_17 : okI P3 I_c21_17 = true := by decide +kernel
theorem w0_c21_17 : (iP1 P3 I_c21_17 T_c21).wf = true := by decide +kernel
theorem k0_c21_17 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P3 I_c21_17 T_c21) = true := by decide +kernel
theorem w1_c21_17 : (iP2 P3 I_c21_17 T_c21).wf = true := by decide +kernel
theorem k1_c21_17 : check (.cut 2 .leaf .leaf) (iP2 P3 I_c21_17 T_c21) = true := by decide +kernel
theorem w2_c21_17 : (iP3 P3 I_c21_17 T_c21).wf = true := by decide +kernel
theorem k2_c21_17 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P3 I_c21_17 T_c21) = true := by decide +kernel
theorem w3_c21_17 : (iP4 P3 I_c21_17 T_c21).wf = true := by decide +kernel
theorem k3_c21_17 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P3 I_c21_17 T_c21) = true := by decide +kernel
theorem bx_c21_17 {l Y x w1 w2 : ℝ} (M : MsgOk T_c21.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c21_17.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c21_17.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c21 l Y x w1 w2 :=
  int_sound ok_c21_17 w0_c21_17 w1_c21_17 w2_c21_17 w3_c21_17 k0_c21_17 k1_c21_17 k2_c21_17 k3_c21_17 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c21_18 : Iv := ⟨(9/32), (5/16), (49631/100000), (28953/50000), (10771/20000), (31713/25000), (29079/25000), (30361/25000), (19/64)⟩
theorem ok_c21_18 : okI P4 I_c21_18 = true := by decide +kernel
theorem w0_c21_18 : (iP1 P4 I_c21_18 T_c21).wf = true := by decide +kernel
theorem k0_c21_18 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_c21_18 T_c21) = true := by decide +kernel
theorem w1_c21_18 : (iP2 P4 I_c21_18 T_c21).wf = true := by decide +kernel
theorem k1_c21_18 : check (.cut 2 .leaf .leaf) (iP2 P4 I_c21_18 T_c21) = true := by decide +kernel
theorem w2_c21_18 : (iP3 P4 I_c21_18 T_c21).wf = true := by decide +kernel
theorem k2_c21_18 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P4 I_c21_18 T_c21) = true := by decide +kernel
theorem w3_c21_18 : (iP4 P4 I_c21_18 T_c21).wf = true := by decide +kernel
theorem k3_c21_18 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P4 I_c21_18 T_c21) = true := by decide +kernel
theorem bx_c21_18 {l Y x w1 w2 : ℝ} (M : MsgOk T_c21.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c21_18.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c21_18.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c21 l Y x w1 w2 :=
  int_sound ok_c21_18 w0_c21_18 w1_c21_18 w2_c21_18 w3_c21_18 k0_c21_18 k1_c21_18 k2_c21_18 k3_c21_18 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c21_19 : Iv := ⟨(5/16), (3/8), (49697/100000), (61889/100000), (2799/5000), (29079/25000), (24521/25000), (106783/100000), (11/32)⟩
theorem ok_c21_19 : okI P3 I_c21_19 = true := by decide +kernel
theorem w0_c21_19 : (iP1 P3 I_c21_19 T_c21).wf = true := by decide +kernel
theorem k0_c21_19 : check (.cut 2 .leaf .leaf) (iP1 P3 I_c21_19 T_c21) = true := by decide +kernel
theorem w1_c21_19 : (iP2 P3 I_c21_19 T_c21).wf = true := by decide +kernel
theorem k1_c21_19 : check (.cut 2 .leaf .leaf) (iP2 P3 I_c21_19 T_c21) = true := by decide +kernel
theorem w2_c21_19 : (iP3 P3 I_c21_19 T_c21).wf = true := by decide +kernel
theorem k2_c21_19 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 1 .leaf .leaf))) (iP3 P3 I_c21_19 T_c21) = true := by decide +kernel
theorem w3_c21_19 : (iP4 P3 I_c21_19 T_c21).wf = true := by decide +kernel
theorem k3_c21_19 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P3 I_c21_19 T_c21) = true := by decide +kernel
theorem bx_c21_19 {l Y x w1 w2 : ℝ} (M : MsgOk T_c21.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c21_19.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c21_19.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c21 l Y x w1 w2 :=
  int_sound ok_c21_19 w0_c21_19 w1_c21_19 w2_c21_19 w3_c21_19 k0_c21_19 k1_c21_19 k2_c21_19 k3_c21_19 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c21_20 : Iv := ⟨(5/16), (11/32), (26943/50000), (1944/3125), (11627/20000), (29079/25000), (21357/20000), (22287/20000), (21/64)⟩
theorem ok_c21_20 : okI P4 I_c21_20 = true := by decide +kernel
theorem w0_c21_20 : (iP1 P4 I_c21_20 T_c21).wf = true := by decide +kernel
theorem k0_c21_20 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_c21_20 T_c21) = true := by decide +kernel
theorem w1_c21_20 : (iP2 P4 I_c21_20 T_c21).wf = true := by decide +kernel
theorem k1_c21_20 : check (.cut 2 .leaf .leaf) (iP2 P4 I_c21_20 T_c21) = true := by decide +kernel
theorem w2_c21_20 : (iP3 P4 I_c21_20 T_c21).wf = true := by decide +kernel
theorem k2_c21_20 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P4 I_c21_20 T_c21) = true := by decide +kernel
theorem w3_c21_20 : (iP4 P4 I_c21_20 T_c21).wf = true := by decide +kernel
theorem k3_c21_20 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P4 I_c21_20 T_c21) = true := by decide +kernel
theorem bx_c21_20 {l Y x w1 w2 : ℝ} (M : MsgOk T_c21.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c21_20.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c21_20.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c21 l Y x w1 w2 :=
  int_sound ok_c21_20 w0_c21_20 w1_c21_20 w2_c21_20 w3_c21_20 k0_c21_20 k1_c21_20 k2_c21_20 k3_c21_20 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c21_21 : Iv := ⟨(11/32), (3/8), (57967/100000), (66333/100000), (62239/100000), (21357/20000), (24521/25000), (51169/50000), (23/64)⟩
theorem ok_c21_21 : okI P4 I_c21_21 = true := by decide +kernel
theorem w0_c21_21 : (iP1 P4 I_c21_21 T_c21).wf = true := by decide +kernel
theorem k0_c21_21 : check (.cut 2 .leaf .leaf) (iP1 P4 I_c21_21 T_c21) = true := by decide +kernel
theorem w1_c21_21 : (iP2 P4 I_c21_21 T_c21).wf = true := by decide +kernel
theorem k1_c21_21 : check (.cut 2 .leaf .leaf) (iP2 P4 I_c21_21 T_c21) = true := by decide +kernel
theorem w2_c21_21 : (iP3 P4 I_c21_21 T_c21).wf = true := by decide +kernel
theorem k2_c21_21 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P4 I_c21_21 T_c21) = true := by decide +kernel
theorem w3_c21_21 : (iP4 P4 I_c21_21 T_c21).wf = true := by decide +kernel
theorem k3_c21_21 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P4 I_c21_21 T_c21) = true := by decide +kernel
theorem bx_c21_21 {l Y x w1 w2 : ℝ} (M : MsgOk T_c21.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c21_21.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c21_21.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c21 l Y x w1 w2 :=
  int_sound ok_c21_21 w0_c21_21 w1_c21_21 w2_c21_21 w3_c21_21 k0_c21_21 k1_c21_21 k2_c21_21 k3_c21_21 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c21_22 : Iv := ⟨(3/8), (13/32), (23617/50000), (27851/50000), (51559/100000), (24521/25000), (90079/100000), (47/50), (25/64)⟩
theorem ok_c21_22 : okI P5 I_c21_22 = true := by decide +kernel
theorem w0_c21_22 : (iP1 P5 I_c21_22 T_c21).wf = true := by decide +kernel
theorem k0_c21_22 : check .leaf (iP1 P5 I_c21_22 T_c21) = true := by decide +kernel
theorem w1_c21_22 : (iP2 P5 I_c21_22 T_c21).wf = true := by decide +kernel
theorem k1_c21_22 : check .leaf (iP2 P5 I_c21_22 T_c21) = true := by decide +kernel
theorem w2_c21_22 : (iP3 P5 I_c21_22 T_c21).wf = true := by decide +kernel
theorem k2_c21_22 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf))) (iP3 P5 I_c21_22 T_c21) = true := by decide +kernel
theorem w3_c21_22 : (iP4 P5 I_c21_22 T_c21).wf = true := by decide +kernel
theorem k3_c21_22 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P5 I_c21_22 T_c21) = true := by decide +kernel
theorem bx_c21_22 {l Y x w1 w2 : ℝ} (M : MsgOk T_c21.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c21_22.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c21_22.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c21 l Y x w1 w2 :=
  int_sound ok_c21_22 w0_c21_22 w1_c21_22 w2_c21_22 w3_c21_22 k0_c21_22 k1_c21_22 k2_c21_22 k3_c21_22 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c21_23 : Iv := ⟨(13/32), (7/16), (50323/100000), (28083/50000), (6661/12500), (90079/100000), (82669/100000), (2697/3125), (27/64)⟩
theorem ok_c21_23 : okI P9 I_c21_23 = true := by decide +kernel
theorem w0_c21_23 : (iP1 P9 I_c21_23 T_c21).wf = true := by decide +kernel
theorem k0_c21_23 : check .leaf (iP1 P9 I_c21_23 T_c21) = true := by decide +kernel
theorem w1_c21_23 : (iP2 P9 I_c21_23 T_c21).wf = true := by decide +kernel
theorem k1_c21_23 : check .leaf (iP2 P9 I_c21_23 T_c21) = true := by decide +kernel
theorem w2_c21_23 : (iP3 P9 I_c21_23 T_c21).wf = true := by decide +kernel
theorem k2_c21_23 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P9 I_c21_23 T_c21) = true := by decide +kernel
theorem w3_c21_23 : (iP4 P9 I_c21_23 T_c21).wf = true := by decide +kernel
theorem k3_c21_23 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P9 I_c21_23 T_c21) = true := by decide +kernel
theorem bx_c21_23 {l Y x w1 w2 : ℝ} (M : MsgOk T_c21.msg l) (lo : (P9.lo:ℝ) ≤ l) (hi : l ≤ (P9.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c21_23.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c21_23.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c21 l Y x w1 w2 :=
  int_sound ok_c21_23 w0_c21_23 w1_c21_23 w2_c21_23 w3_c21_23 k0_c21_23 k1_c21_23 k2_c21_23 k3_c21_23 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c21_24 : Iv := ⟨(13/32), (7/16), (6631/12500), (29467/50000), (14009/25000), (90079/100000), (82669/100000), (2697/3125), (27/64)⟩
theorem ok_c21_24 : okI P10 I_c21_24 = true := by decide +kernel
theorem w0_c21_24 : (iP1 P10 I_c21_24 T_c21).wf = true := by decide +kernel
theorem k0_c21_24 : check .leaf (iP1 P10 I_c21_24 T_c21) = true := by decide +kernel
theorem w1_c21_24 : (iP2 P10 I_c21_24 T_c21).wf = true := by decide +kernel
theorem k1_c21_24 : check .leaf (iP2 P10 I_c21_24 T_c21) = true := by decide +kernel
theorem w2_c21_24 : (iP3 P10 I_c21_24 T_c21).wf = true := by decide +kernel
theorem k2_c21_24 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P10 I_c21_24 T_c21) = true := by decide +kernel
theorem w3_c21_24 : (iP4 P10 I_c21_24 T_c21).wf = true := by decide +kernel
theorem k3_c21_24 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P10 I_c21_24 T_c21) = true := by decide +kernel
theorem bx_c21_24 {l Y x w1 w2 : ℝ} (M : MsgOk T_c21.msg l) (lo : (P10.lo:ℝ) ≤ l) (hi : l ≤ (P10.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c21_24.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c21_24.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c21 l Y x w1 w2 :=
  int_sound ok_c21_24 w0_c21_24 w1_c21_24 w2_c21_24 w3_c21_24 k0_c21_24 k1_c21_24 k2_c21_24 k3_c21_24 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c21_25 : Iv := ⟨(3/8), (13/32), (52361/100000), (30403/50000), (28337/50000), (24521/25000), (90079/100000), (47/50), (25/64)⟩
theorem ok_c21_25 : okI P6 I_c21_25 = true := by decide +kernel
theorem w0_c21_25 : (iP1 P6 I_c21_25 T_c21).wf = true := by decide +kernel
theorem k0_c21_25 : check (.cut 2 .leaf .leaf) (iP1 P6 I_c21_25 T_c21) = true := by decide +kernel
theorem w1_c21_25 : (iP2 P6 I_c21_25 T_c21).wf = true := by decide +kernel
theorem k1_c21_25 : check .leaf (iP2 P6 I_c21_25 T_c21) = true := by decide +kernel
theorem w2_c21_25 : (iP3 P6 I_c21_25 T_c21).wf = true := by decide +kernel
theorem k2_c21_25 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP3 P6 I_c21_25 T_c21) = true := by decide +kernel
theorem w3_c21_25 : (iP4 P6 I_c21_25 T_c21).wf = true := by decide +kernel
theorem k3_c21_25 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P6 I_c21_25 T_c21) = true := by decide +kernel
theorem bx_c21_25 {l Y x w1 w2 : ℝ} (M : MsgOk T_c21.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c21_25.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c21_25.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c21 l Y x w1 w2 :=
  int_sound ok_c21_25 w0_c21_25 w1_c21_25 w2_c21_25 w3_c21_25 k0_c21_25 k1_c21_25 k2_c21_25 k3_c21_25 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c21_26 : Iv := ⟨(13/32), (7/16), (27851/50000), (257/400), (60069/100000), (90079/100000), (82669/100000), (2697/3125), (27/64)⟩
theorem ok_c21_26 : okI P6 I_c21_26 = true := by decide +kernel
theorem w0_c21_26 : (iP1 P6 I_c21_26 T_c21).wf = true := by decide +kernel
theorem k0_c21_26 : check (.cut 2 .leaf .leaf) (iP1 P6 I_c21_26 T_c21) = true := by decide +kernel
theorem w1_c21_26 : (iP2 P6 I_c21_26 T_c21).wf = true := by decide +kernel
theorem k1_c21_26 : check .leaf (iP2 P6 I_c21_26 T_c21) = true := by decide +kernel
theorem w2_c21_26 : (iP3 P6 I_c21_26 T_c21).wf = true := by decide +kernel
theorem k2_c21_26 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P6 I_c21_26 T_c21) = true := by decide +kernel
theorem w3_c21_26 : (iP4 P6 I_c21_26 T_c21).wf = true := by decide +kernel
theorem k3_c21_26 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P6 I_c21_26 T_c21) = true := by decide +kernel
theorem bx_c21_26 {l Y x w1 w2 : ℝ} (M : MsgOk T_c21.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c21_26.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c21_26.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c21 l Y x w1 w2 :=
  int_sound ok_c21_26 w0_c21_26 w1_c21_26 w2_c21_26 w3_c21_26 k0_c21_26 k1_c21_26 k2_c21_26 k3_c21_26 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c21_27 : Iv := ⟨(7/16), (1/2), (53319/100000), (32551/50000), (11877/20000), (82669/100000), (13863/20000), (9471/12500), (15/32)⟩
theorem ok_c21_27 : okI P5 I_c21_27 = true := by decide +kernel
theorem w0_c21_27 : (iP1 P5 I_c21_27 T_c21).wf = true := by decide +kernel
theorem k0_c21_27 : check .leaf (iP1 P5 I_c21_27 T_c21) = true := by decide +kernel
theorem w1_c21_27 : (iP2 P5 I_c21_27 T_c21).wf = true := by decide +kernel
theorem k1_c21_27 : check .leaf (iP2 P5 I_c21_27 T_c21) = true := by decide +kernel
theorem w2_c21_27 : (iP3 P5 I_c21_27 T_c21).wf = true := by decide +kernel
theorem k2_c21_27 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P5 I_c21_27 T_c21) = true := by decide +kernel
theorem w3_c21_27 : (iP4 P5 I_c21_27 T_c21).wf = true := by decide +kernel
theorem k3_c21_27 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P5 I_c21_27 T_c21) = true := by decide +kernel
theorem bx_c21_27 {l Y x w1 w2 : ℝ} (M : MsgOk T_c21.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c21_27.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c21_27.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c21 l Y x w1 w2 :=
  int_sound ok_c21_27 w0_c21_27 w1_c21_27 w2_c21_27 w3_c21_27 k0_c21_27 k1_c21_27 k2_c21_27 k3_c21_27 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c21_28 : Iv := ⟨(7/16), (1/2), (29467/50000), (70803/100000), (32523/50000), (82669/100000), (13863/20000), (9471/12500), (15/32)⟩
theorem ok_c21_28 : okI P6 I_c21_28 = true := by decide +kernel
theorem w0_c21_28 : (iP1 P6 I_c21_28 T_c21).wf = true := by decide +kernel
theorem k0_c21_28 : check .leaf (iP1 P6 I_c21_28 T_c21) = true := by decide +kernel
theorem w1_c21_28 : (iP2 P6 I_c21_28 T_c21).wf = true := by decide +kernel
theorem k1_c21_28 : check .leaf (iP2 P6 I_c21_28 T_c21) = true := by decide +kernel
theorem w2_c21_28 : (iP3 P6 I_c21_28 T_c21).wf = true := by decide +kernel
theorem k2_c21_28 : check (.cut 2 .leaf .leaf) (iP3 P6 I_c21_28 T_c21) = true := by decide +kernel
theorem w3_c21_28 : (iP4 P6 I_c21_28 T_c21).wf = true := by decide +kernel
theorem k3_c21_28 : check (.cut 2 .leaf .leaf) (iP4 P6 I_c21_28 T_c21) = true := by decide +kernel
theorem bx_c21_28 {l Y x w1 w2 : ℝ} (M : MsgOk T_c21.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c21_28.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c21_28.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c21 l Y x w1 w2 :=
  int_sound ok_c21_28 w0_c21_28 w1_c21_28 w2_c21_28 w3_c21_28 k0_c21_28 k1_c21_28 k2_c21_28 k3_c21_28 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c21_29 : Iv := ⟨(3/8), (7/16), (28619/50000), (34649/50000), (63451/100000), (24521/25000), (82669/100000), (45039/50000), (13/32)⟩
theorem ok_c21_29 : okI P3 I_c21_29 = true := by decide +kernel
theorem w0_c21_29 : (iP1 P3 I_c21_29 T_c21).wf = true := by decide +kernel
theorem k0_c21_29 : check (.cut 2 .leaf .leaf) (iP1 P3 I_c21_29 T_c21) = true := by decide +kernel
theorem w1_c21_29 : (iP2 P3 I_c21_29 T_c21).wf = true := by decide +kernel
theorem k1_c21_29 : check .leaf (iP2 P3 I_c21_29 T_c21) = true := by decide +kernel
theorem w2_c21_29 : (iP3 P3 I_c21_29 T_c21).wf = true := by decide +kernel
theorem k2_c21_29 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P3 I_c21_29 T_c21) = true := by decide +kernel
theorem w3_c21_29 : (iP4 P3 I_c21_29 T_c21).wf = true := by decide +kernel
theorem k3_c21_29 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P3 I_c21_29 T_c21) = true := by decide +kernel
theorem bx_c21_29 {l Y x w1 w2 : ℝ} (M : MsgOk T_c21.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c21_29.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c21_29.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c21 l Y x w1 w2 :=
  int_sound ok_c21_29 w0_c21_29 w1_c21_29 w2_c21_29 w3_c21_29 k0_c21_29 k1_c21_29 k2_c21_29 k3_c21_29 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c21_30 : Iv := ⟨(3/8), (7/16), (61889/100000), (9263/12500), (8523/12500), (24521/25000), (82669/100000), (45039/50000), (13/32)⟩
theorem ok_c21_30 : okI P4 I_c21_30 = true := by decide +kernel
theorem w0_c21_30 : (iP1 P4 I_c21_30 T_c21).wf = true := by decide +kernel
theorem k0_c21_30 : check (.cut 2 .leaf .leaf) (iP1 P4 I_c21_30 T_c21) = true := by decide +kernel
theorem w1_c21_30 : (iP2 P4 I_c21_30 T_c21).wf = true := by decide +kernel
theorem k1_c21_30 : check (.cut 2 .leaf .leaf) (iP2 P4 I_c21_30 T_c21) = true := by decide +kernel
theorem w2_c21_30 : (iP3 P4 I_c21_30 T_c21).wf = true := by decide +kernel
theorem k2_c21_30 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P4 I_c21_30 T_c21) = true := by decide +kernel
theorem w3_c21_30 : (iP4 P4 I_c21_30 T_c21).wf = true := by decide +kernel
theorem k3_c21_30 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P4 I_c21_30 T_c21) = true := by decide +kernel
theorem bx_c21_30 {l Y x w1 w2 : ℝ} (M : MsgOk T_c21.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c21_30.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c21_30.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c21 l Y x w1 w2 :=
  int_sound ok_c21_30 w0_c21_30 w1_c21_30 w2_c21_30 w3_c21_30 k0_c21_30 k1_c21_30 k2_c21_30 k3_c21_30 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c21_31 : Iv := ⟨(7/16), (1/2), (257/400), (40657/50000), (73147/100000), (82669/100000), (13863/20000), (9471/12500), (15/32)⟩
theorem ok_c21_31 : okI P2 I_c21_31 = true := by decide +kernel
theorem w0_c21_31 : (iP1 P2 I_c21_31 T_c21).wf = true := by decide +kernel
theorem k0_c21_31 : check (.cut 2 .leaf .leaf) (iP1 P2 I_c21_31 T_c21) = true := by decide +kernel
theorem w1_c21_31 : (iP2 P2 I_c21_31 T_c21).wf = true := by decide +kernel
theorem k1_c21_31 : check .leaf (iP2 P2 I_c21_31 T_c21) = true := by decide +kernel
theorem w2_c21_31 : (iP3 P2 I_c21_31 T_c21).wf = true := by decide +kernel
theorem k2_c21_31 : check (.cut 2 .leaf .leaf) (iP3 P2 I_c21_31 T_c21) = true := by decide +kernel
theorem w3_c21_31 : (iP4 P2 I_c21_31 T_c21).wf = true := by decide +kernel
theorem k3_c21_31 : check (.cut 2 .leaf .leaf) (iP4 P2 I_c21_31 T_c21) = true := by decide +kernel
theorem bx_c21_31 {l Y x w1 w2 : ℝ} (M : MsgOk T_c21.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c21_31.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c21_31.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c21 l Y x w1 w2 :=
  int_sound ok_c21_31 w0_c21_31 w1_c21_31 w2_c21_31 w3_c21_31 k0_c21_31 k1_c21_31 k2_c21_31 k3_c21_31 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c21_32 : Iv := ⟨(1/2), (5/8), (11811/20000), (16549/20000), (35801/50000), (13863/20000), (47001/100000), (1798/3125), (9/16)⟩
theorem ok_c21_32 : okI P1 I_c21_32 = true := by decide +kernel
theorem w0_c21_32 : (iP1 P1 I_c21_32 T_c21).wf = true := by decide +kernel
theorem k0_c21_32 : check .leaf (iP1 P1 I_c21_32 T_c21) = true := by decide +kernel
theorem w1_c21_32 : (iP2 P1 I_c21_32 T_c21).wf = true := by decide +kernel
theorem k1_c21_32 : check .leaf (iP2 P1 I_c21_32 T_c21) = true := by decide +kernel
theorem w2_c21_32 : (iP3 P1 I_c21_32 T_c21).wf = true := by decide +kernel
theorem k2_c21_32 : check (.cut 2 .leaf .leaf) (iP3 P1 I_c21_32 T_c21) = true := by decide +kernel
theorem w3_c21_32 : (iP4 P1 I_c21_32 T_c21).wf = true := by decide +kernel
theorem k3_c21_32 : check (.cut 2 .leaf .leaf) (iP4 P1 I_c21_32 T_c21) = true := by decide +kernel
theorem bx_c21_32 {l Y x w1 w2 : ℝ} (M : MsgOk T_c21.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c21_32.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c21_32.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c21 l Y x w1 w2 :=
  int_sound ok_c21_32 w0_c21_32 w1_c21_32 w2_c21_32 w3_c21_32 k0_c21_32 k1_c21_32 k2_c21_32 k3_c21_32 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c21_33 : Iv := ⟨(1/2), (5/8), (70803/100000), (94341/100000), (2602/3125), (13863/20000), (47001/100000), (1798/3125), (9/16)⟩
theorem ok_c21_33 : okI P2 I_c21_33 = true := by decide +kernel
theorem w0_c21_33 : (iP1 P2 I_c21_33 T_c21).wf = true := by decide +kernel
theorem k0_c21_33 : check .leaf (iP1 P2 I_c21_33 T_c21) = true := by decide +kernel
theorem w1_c21_33 : (iP2 P2 I_c21_33 T_c21).wf = true := by decide +kernel
theorem k1_c21_33 : check .leaf (iP2 P2 I_c21_33 T_c21) = true := by decide +kernel
theorem w2_c21_33 : (iP3 P2 I_c21_33 T_c21).wf = true := by decide +kernel
theorem k2_c21_33 : check .leaf (iP3 P2 I_c21_33 T_c21) = true := by decide +kernel
theorem w3_c21_33 : (iP4 P2 I_c21_33 T_c21).wf = true := by decide +kernel
theorem k3_c21_33 : check .leaf (iP4 P2 I_c21_33 T_c21) = true := by decide +kernel
theorem bx_c21_33 {l Y x w1 w2 : ℝ} (M : MsgOk T_c21.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c21_33.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c21_33.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c21 l Y x w1 w2 :=
  int_sound ok_c21_33 w0_c21_33 w1_c21_33 w2_c21_33 w3_c21_33 k0_c21_33 k1_c21_33 k2_c21_33 k3_c21_33 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c21_34 : Iv := ⟨(5/8), (3/4), (34813/50000), (21173/20000), (4469/5000), (47001/100000), (28769/100000), (37469/100000), (11/16)⟩
theorem ok_c21_34 : okI P0 I_c21_34 = true := by decide +kernel
theorem w0_c21_34 : (iP1 P0 I_c21_34 T_c21).wf = true := by decide +kernel
theorem k0_c21_34 : check .leaf (iP1 P0 I_c21_34 T_c21) = true := by decide +kernel
theorem w1_c21_34 : (iP2 P0 I_c21_34 T_c21).wf = true := by decide +kernel
theorem k1_c21_34 : check .leaf (iP2 P0 I_c21_34 T_c21) = true := by decide +kernel
theorem w2_c21_34 : (iP3 P0 I_c21_34 T_c21).wf = true := by decide +kernel
theorem k2_c21_34 : check .leaf (iP3 P0 I_c21_34 T_c21) = true := by decide +kernel
theorem w3_c21_34 : (iP4 P0 I_c21_34 T_c21).wf = true := by decide +kernel
theorem k3_c21_34 : check .leaf (iP4 P0 I_c21_34 T_c21) = true := by decide +kernel
theorem bx_c21_34 {l Y x w1 w2 : ℝ} (M : MsgOk T_c21.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c21_34.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c21_34.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c21 l Y x w1 w2 :=
  int_sound ok_c21_34 w0_c21_34 w1_c21_34 w2_c21_34 w3_c21_34 k0_c21_34 k1_c21_34 k2_c21_34 k3_c21_34 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c21_35 : Iv := ⟨(3/4), (7/8), (15837/20000), (116197/100000), (19879/20000), (28769/100000), (6677/50000), (20763/100000), (13/16)⟩
theorem ok_c21_35 : okI P0 I_c21_35 = true := by decide +kernel
theorem w0_c21_35 : (iP1 P0 I_c21_35 T_c21).wf = true := by decide +kernel
theorem k0_c21_35 : check .leaf (iP1 P0 I_c21_35 T_c21) = true := by decide +kernel
theorem w1_c21_35 : (iP2 P0 I_c21_35 T_c21).wf = true := by decide +kernel
theorem k1_c21_35 : check .leaf (iP2 P0 I_c21_35 T_c21) = true := by decide +kernel
theorem w2_c21_35 : (iP3 P0 I_c21_35 T_c21).wf = true := by decide +kernel
theorem k2_c21_35 : check .leaf (iP3 P0 I_c21_35 T_c21) = true := by decide +kernel
theorem w3_c21_35 : (iP4 P0 I_c21_35 T_c21).wf = true := by decide +kernel
theorem k3_c21_35 : check .leaf (iP4 P0 I_c21_35 T_c21) = true := by decide +kernel
theorem bx_c21_35 {l Y x w1 w2 : ℝ} (M : MsgOk T_c21.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c21_35.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c21_35.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c21 l Y x w1 w2 :=
  int_sound ok_c21_35 w0_c21_35 w1_c21_35 w2_c21_35 w3_c21_35 k0_c21_35 k1_c21_35 k2_c21_35 k3_c21_35 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c21_36 : Iv := ⟨(7/8), (1), (8791/10000), (125561/100000), (108499/100000), (6677/50000), (0), (0), (1)⟩
theorem ok_c21_36 : okI P0 I_c21_36 = true := by decide +kernel
theorem w0_c21_36 : (iP1 P0 I_c21_36 T_c21).wf = true := by decide +kernel
theorem k0_c21_36 : check .leaf (iP1 P0 I_c21_36 T_c21) = true := by decide +kernel
theorem w1_c21_36 : (iP2 P0 I_c21_36 T_c21).wf = true := by decide +kernel
theorem k1_c21_36 : check .leaf (iP2 P0 I_c21_36 T_c21) = true := by decide +kernel
theorem w2_c21_36 : (iP3 P0 I_c21_36 T_c21).wf = true := by decide +kernel
theorem k2_c21_36 : check .leaf (iP3 P0 I_c21_36 T_c21) = true := by decide +kernel
theorem w3_c21_36 : (iP4 P0 I_c21_36 T_c21).wf = true := by decide +kernel
theorem k3_c21_36 : check .leaf (iP4 P0 I_c21_36 T_c21) = true := by decide +kernel
theorem bx_c21_36 {l Y x w1 w2 : ℝ} (M : MsgOk T_c21.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c21_36.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c21_36.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c21 l Y x w1 w2 :=
  int_sound ok_c21_36 w0_c21_36 w1_c21_36 w2_c21_36 w3_c21_36 k0_c21_36 k1_c21_36 k2_c21_36 k3_c21_36 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r21_0 : Iv := ⟨(0), (1/512), (0), (61/12500), (123/50000), (0), (623833/100000), (77979/12500), (1)⟩
theorem ok_r21_0 : okT P0 I_r21_0 = true := by decide +kernel
theorem w0_r21_0 : (tP1 P0 I_r21_0 T_r21).wf = true := by decide +kernel
theorem k0_r21_0 : check .leaf (tP1 P0 I_r21_0 T_r21) = true := by decide +kernel
theorem w1_r21_0 : (tP2 P0 I_r21_0 T_r21).wf = true := by decide +kernel
theorem k1_r21_0 : check .leaf (tP2 P0 I_r21_0 T_r21) = true := by decide +kernel
theorem w2_r21_0 : (tP3 P0 I_r21_0 T_r21).wf = true := by decide +kernel
theorem k2_r21_0 : check .leaf (tP3 P0 I_r21_0 T_r21) = true := by decide +kernel
theorem w3_r21_0 : (tP4 P0 I_r21_0 T_r21).wf = true := by decide +kernel
theorem k3_r21_0 : check .leaf (tP4 P0 I_r21_0 T_r21) = true := by decide +kernel
theorem bx_r21_0 {l Y x w1 w2 : ℝ} (M : MsgOk T_r21.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he1 : Real.exp (-Y) ≤ (I_r21_0.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r21 l Y x w1 w2 :=
  tail_sound ok_r21_0 w0_r21_0 w1_r21_0 w2_r21_0 w3_r21_0 k0_r21_0 k1_r21_0 k2_r21_0 k3_r21_0 M lo hi Y0 he1 x0 x1 hr
def I_r21_1 : Iv := ⟨(1/512), (1/256), (313/100000), (39/4000), (323/50000), (623833/100000), (277259/50000), (116657/20000), (3/1024)⟩
theorem ok_r21_1 : okI P0 I_r21_1 = true := by decide +kernel
theorem w0_r21_1 : (iP1 P0 I_r21_1 T_r21).wf = true := by decide +kernel
theorem k0_r21_1 : check .leaf (iP1 P0 I_r21_1 T_r21) = true := by decide +kernel
theorem w1_r21_1 : (iP2 P0 I_r21_1 T_r21).wf = true := by decide +kernel
theorem k1_r21_1 : check .leaf (iP2 P0 I_r21_1 T_r21) = true := by decide +kernel
theorem w2_r21_1 : (iP3 P0 I_r21_1 T_r21).wf = true := by decide +kernel
theorem k2_r21_1 : check .leaf (iP3 P0 I_r21_1 T_r21) = true := by decide +kernel
theorem w3_r21_1 : (iP4 P0 I_r21_1 T_r21).wf = true := by decide +kernel
theorem k3_r21_1 : check .leaf (iP4 P0 I_r21_1 T_r21) = true := by decide +kernel
theorem bx_r21_1 {l Y x w1 w2 : ℝ} (M : MsgOk T_r21.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r21_1.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r21_1.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r21 l Y x w1 w2 :=
  int_sound ok_r21_1 w0_r21_1 w1_r21_1 w2_r21_1 w3_r21_1 k0_r21_1 k1_r21_1 k2_r21_1 k3_r21_1 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r21_2 : Iv := ⟨(1/256), (1/128), (313/50000), (1941/100000), (1287/100000), (277259/50000), (121301/25000), (513971/100000), (3/512)⟩
theorem ok_r21_2 : okI P0 I_r21_2 = true := by decide +kernel
theorem w0_r21_2 : (iP1 P0 I_r21_2 T_r21).wf = true := by decide +kernel
theorem k0_r21_2 : check .leaf (iP1 P0 I_r21_2 T_r21) = true := by decide +kernel
theorem w1_r21_2 : (iP2 P0 I_r21_2 T_r21).wf = true := by decide +kernel
theorem k1_r21_2 : check .leaf (iP2 P0 I_r21_2 T_r21) = true := by decide +kernel
theorem w2_r21_2 : (iP3 P0 I_r21_2 T_r21).wf = true := by decide +kernel
theorem k2_r21_2 : check .leaf (iP3 P0 I_r21_2 T_r21) = true := by decide +kernel
theorem w3_r21_2 : (iP4 P0 I_r21_2 T_r21).wf = true := by decide +kernel
theorem k3_r21_2 : check .leaf (iP4 P0 I_r21_2 T_r21) = true := by decide +kernel
theorem bx_r21_2 {l Y x w1 w2 : ℝ} (M : MsgOk T_r21.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r21_2.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r21_2.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r21 l Y x w1 w2 :=
  int_sound ok_r21_2 w0_r21_2 w1_r21_2 w2_r21_2 w3_r21_2 k0_r21_2 k1_r21_2 k2_r21_2 k3_r21_2 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r21_3 : Iv := ⟨(1/128), (1/64), (1249/100000), (1923/50000), (1279/50000), (121301/25000), (415889/100000), (27791/6250), (3/256)⟩
theorem ok_r21_3 : okI P0 I_r21_3 = true := by decide +kernel
theorem w0_r21_3 : (iP1 P0 I_r21_3 T_r21).wf = true := by decide +kernel
theorem k0_r21_3 : check .leaf (iP1 P0 I_r21_3 T_r21) = true := by decide +kernel
theorem w1_r21_3 : (iP2 P0 I_r21_3 T_r21).wf = true := by decide +kernel
theorem k1_r21_3 : check .leaf (iP2 P0 I_r21_3 T_r21) = true := by decide +kernel
theorem w2_r21_3 : (iP3 P0 I_r21_3 T_r21).wf = true := by decide +kernel
theorem k2_r21_3 : check .leaf (iP3 P0 I_r21_3 T_r21) = true := by decide +kernel
theorem w3_r21_3 : (iP4 P0 I_r21_3 T_r21).wf = true := by decide +kernel
theorem k3_r21_3 : check .leaf (iP4 P0 I_r21_3 T_r21) = true := by decide +kernel
theorem bx_r21_3 {l Y x w1 w2 : ℝ} (M : MsgOk T_r21.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r21_3.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r21_3.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r21 l Y x w1 w2 :=
  int_sound ok_r21_3 w0_r21_3 w1_r21_3 w2_r21_3 w3_r21_3 k0_r21_3 k1_r21_3 k2_r21_3 k3_r21_3 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r21_4 : Iv := ⟨(1/64), (1/32), (621/25000), (7551/100000), (5051/100000), (415889/100000), (173287/50000), (375341/100000), (3/128)⟩
theorem ok_r21_4 : okI P0 I_r21_4 = true := by decide +kernel
theorem w0_r21_4 : (iP1 P0 I_r21_4 T_r21).wf = true := by decide +kernel
theorem k0_r21_4 : check .leaf (iP1 P0 I_r21_4 T_r21) = true := by decide +kernel
theorem w1_r21_4 : (iP2 P0 I_r21_4 T_r21).wf = true := by decide +kernel
theorem k1_r21_4 : check .leaf (iP2 P0 I_r21_4 T_r21) = true := by decide +kernel
theorem w2_r21_4 : (iP3 P0 I_r21_4 T_r21).wf = true := by decide +kernel
theorem k2_r21_4 : check .leaf (iP3 P0 I_r21_4 T_r21) = true := by decide +kernel
theorem w3_r21_4 : (iP4 P0 I_r21_4 T_r21).wf = true := by decide +kernel
theorem k3_r21_4 : check .leaf (iP4 P0 I_r21_4 T_r21) = true := by decide +kernel
theorem bx_r21_4 {l Y x w1 w2 : ℝ} (M : MsgOk T_r21.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r21_4.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r21_4.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r21 l Y x w1 w2 :=
  int_sound ok_r21_4 w0_r21_4 w1_r21_4 w2_r21_4 w3_r21_4 k0_r21_4 k1_r21_4 k2_r21_4 k3_r21_4 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r21_5 : Iv := ⟨(1/32), (1/16), (1227/25000), (3643/25000), (4929/50000), (173287/50000), (13863/5000), (153013/50000), (3/64)⟩
theorem ok_r21_5 : okI P0 I_r21_5 = true := by decide +kernel
theorem w0_r21_5 : (iP1 P0 I_r21_5 T_r21).wf = true := by decide +kernel
theorem k0_r21_5 : check .leaf (iP1 P0 I_r21_5 T_r21) = true := by decide +kernel
theorem w1_r21_5 : (iP2 P0 I_r21_5 T_r21).wf = true := by decide +kernel
theorem k1_r21_5 : check .leaf (iP2 P0 I_r21_5 T_r21) = true := by decide +kernel
theorem w2_r21_5 : (iP3 P0 I_r21_5 T_r21).wf = true := by decide +kernel
theorem k2_r21_5 : check .leaf (iP3 P0 I_r21_5 T_r21) = true := by decide +kernel
theorem w3_r21_5 : (iP4 P0 I_r21_5 T_r21).wf = true := by decide +kernel
theorem k3_r21_5 : check .leaf (iP4 P0 I_r21_5 T_r21) = true := by decide +kernel
theorem bx_r21_5 {l Y x w1 w2 : ℝ} (M : MsgOk T_r21.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r21_5.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r21_5.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r21 l Y x w1 w2 :=
  int_sound ok_r21_5 w0_r21_5 w1_r21_5 w2_r21_5 w3_r21_5 k0_r21_5 k1_r21_5 k2_r21_5 k3_r21_5 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r21_6 : Iv := ⟨(1/16), (1/8), (9587/100000), (3411/12500), (1883/10000), (13863/5000), (41589/20000), (29589/12500), (3/32)⟩
theorem ok_r21_6 : okI P0 I_r21_6 = true := by decide +kernel
theorem w0_r21_6 : (iP1 P0 I_r21_6 T_r21).wf = true := by decide +kernel
theorem k0_r21_6 : check .leaf (iP1 P0 I_r21_6 T_r21) = true := by decide +kernel
theorem w1_r21_6 : (iP2 P0 I_r21_6 T_r21).wf = true := by decide +kernel
theorem k1_r21_6 : check .leaf (iP2 P0 I_r21_6 T_r21) = true := by decide +kernel
theorem w2_r21_6 : (iP3 P0 I_r21_6 T_r21).wf = true := by decide +kernel
theorem k2_r21_6 : check .leaf (iP3 P0 I_r21_6 T_r21) = true := by decide +kernel
theorem w3_r21_6 : (iP4 P0 I_r21_6 T_r21).wf = true := by decide +kernel
theorem k3_r21_6 : check .leaf (iP4 P0 I_r21_6 T_r21) = true := by decide +kernel
theorem bx_r21_6 {l Y x w1 w2 : ℝ} (M : MsgOk T_r21.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r21_6.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r21_6.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r21 l Y x w1 w2 :=
  int_sound ok_r21_6 w0_r21_6 w1_r21_6 w2_r21_6 w3_r21_6 k0_r21_6 k1_r21_6 k2_r21_6 k3_r21_6 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r21_7 : Iv := ⟨(1/8), (3/16), (573/3125), (4821/12500), (7241/25000), (41589/20000), (83699/50000), (185629/100000), (5/32)⟩
theorem ok_r21_7 : okI P0 I_r21_7 = true := by decide +kernel
theorem w0_r21_7 : (iP1 P0 I_r21_7 T_r21).wf = true := by decide +kernel
theorem k0_r21_7 : check .leaf (iP1 P0 I_r21_7 T_r21) = true := by decide +kernel
theorem w1_r21_7 : (iP2 P0 I_r21_7 T_r21).wf = true := by decide +kernel
theorem k1_r21_7 : check .leaf (iP2 P0 I_r21_7 T_r21) = true := by decide +kernel
theorem w2_r21_7 : (iP3 P0 I_r21_7 T_r21).wf = true := by decide +kernel
theorem k2_r21_7 : check .leaf (iP3 P0 I_r21_7 T_r21) = true := by decide +kernel
theorem w3_r21_7 : (iP4 P0 I_r21_7 T_r21).wf = true := by decide +kernel
theorem k3_r21_7 : check .leaf (iP4 P0 I_r21_7 T_r21) = true := by decide +kernel
theorem bx_r21_7 {l Y x w1 w2 : ℝ} (M : MsgOk T_r21.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r21_7.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r21_7.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r21 l Y x w1 w2 :=
  int_sound ok_r21_7 w0_r21_7 w1_r21_7 w2_r21_7 w3_r21_7 k0_r21_7 k1_r21_7 k2_r21_7 k3_r21_7 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r21_8 : Iv := ⟨(3/16), (1/4), (1319/5000), (1522/3125), (7633/20000), (83699/50000), (13863/10000), (75991/50000), (7/32)⟩
theorem ok_r21_8 : okI P0 I_r21_8 = true := by decide +kernel
theorem w0_r21_8 : (iP1 P0 I_r21_8 T_r21).wf = true := by decide +kernel
theorem k0_r21_8 : check .leaf (iP1 P0 I_r21_8 T_r21) = true := by decide +kernel
theorem w1_r21_8 : (iP2 P0 I_r21_8 T_r21).wf = true := by decide +kernel
theorem k1_r21_8 : check .leaf (iP2 P0 I_r21_8 T_r21) = true := by decide +kernel
theorem w2_r21_8 : (iP3 P0 I_r21_8 T_r21).wf = true := by decide +kernel
theorem k2_r21_8 : check .leaf (iP3 P0 I_r21_8 T_r21) = true := by decide +kernel
theorem w3_r21_8 : (iP4 P0 I_r21_8 T_r21).wf = true := by decide +kernel
theorem k3_r21_8 : check .leaf (iP4 P0 I_r21_8 T_r21) = true := by decide +kernel
theorem bx_r21_8 {l Y x w1 w2 : ℝ} (M : MsgOk T_r21.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r21_8.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r21_8.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r21 l Y x w1 w2 :=
  int_sound ok_r21_8 w0_r21_8 w1_r21_8 w2_r21_8 w3_r21_8 k0_r21_8 k1_r21_8 k2_r21_8 k3_r21_8 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r21_9 : Iv := ⟨(1/4), (3/8), (1353/4000), (66333/100000), (10279/20000), (13863/10000), (24521/25000), (58157/50000), (5/16)⟩
theorem ok_r21_9 : okI P0 I_r21_9 = true := by decide +kernel
theorem w0_r21_9 : (iP1 P0 I_r21_9 T_r21).wf = true := by decide +kernel
theorem k0_r21_9 : check .leaf (iP1 P0 I_r21_9 T_r21) = true := by decide +kernel
theorem w1_r21_9 : (iP2 P0 I_r21_9 T_r21).wf = true := by decide +kernel
theorem k1_r21_9 : check .leaf (iP2 P0 I_r21_9 T_r21) = true := by decide +kernel
theorem w2_r21_9 : (iP3 P0 I_r21_9 T_r21).wf = true := by decide +kernel
theorem k2_r21_9 : check .leaf (iP3 P0 I_r21_9 T_r21) = true := by decide +kernel
theorem w3_r21_9 : (iP4 P0 I_r21_9 T_r21).wf = true := by decide +kernel
theorem k3_r21_9 : check .leaf (iP4 P0 I_r21_9 T_r21) = true := by decide +kernel
theorem bx_r21_9 {l Y x w1 w2 : ℝ} (M : MsgOk T_r21.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r21_9.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r21_9.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r21 l Y x w1 w2 :=
  int_sound ok_r21_9 w0_r21_9 w1_r21_9 w2_r21_9 w3_r21_9 k0_r21_9 k1_r21_9 k2_r21_9 k3_r21_9 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r21_10 : Iv := ⟨(3/8), (1/2), (23617/50000), (40657/50000), (1643/2500), (24521/25000), (13863/20000), (82667/100000), (7/16)⟩
theorem ok_r21_10 : okI P0 I_r21_10 = true := by decide +kernel
theorem w0_r21_10 : (iP1 P0 I_r21_10 T_r21).wf = true := by decide +kernel
theorem k0_r21_10 : check .leaf (iP1 P0 I_r21_10 T_r21) = true := by decide +kernel
theorem w1_r21_10 : (iP2 P0 I_r21_10 T_r21).wf = true := by decide +kernel
theorem k1_r21_10 : check .leaf (iP2 P0 I_r21_10 T_r21) = true := by decide +kernel
theorem w2_r21_10 : (iP3 P0 I_r21_10 T_r21).wf = true := by decide +kernel
theorem k2_r21_10 : check .leaf (iP3 P0 I_r21_10 T_r21) = true := by decide +kernel
theorem w3_r21_10 : (iP4 P0 I_r21_10 T_r21).wf = true := by decide +kernel
theorem k3_r21_10 : check .leaf (iP4 P0 I_r21_10 T_r21) = true := by decide +kernel
theorem bx_r21_10 {l Y x w1 w2 : ℝ} (M : MsgOk T_r21.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r21_10.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r21_10.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r21 l Y x w1 w2 :=
  int_sound ok_r21_10 w0_r21_10 w1_r21_10 w2_r21_10 w3_r21_10 k0_r21_10 k1_r21_10 k2_r21_10 k3_r21_10 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r21_11 : Iv := ⟨(1/2), (5/8), (11811/20000), (94341/100000), (9781/12500), (13863/20000), (47001/100000), (1798/3125), (9/16)⟩
theorem ok_r21_11 : okI P0 I_r21_11 = true := by decide +kernel
theorem w0_r21_11 : (iP1 P0 I_r21_11 T_r21).wf = true := by decide +kernel
theorem k0_r21_11 : check .leaf (iP1 P0 I_r21_11 T_r21) = true := by decide +kernel
theorem w1_r21_11 : (iP2 P0 I_r21_11 T_r21).wf = true := by decide +kernel
theorem k1_r21_11 : check .leaf (iP2 P0 I_r21_11 T_r21) = true := by decide +kernel
theorem w2_r21_11 : (iP3 P0 I_r21_11 T_r21).wf = true := by decide +kernel
theorem k2_r21_11 : check .leaf (iP3 P0 I_r21_11 T_r21) = true := by decide +kernel
theorem w3_r21_11 : (iP4 P0 I_r21_11 T_r21).wf = true := by decide +kernel
theorem k3_r21_11 : check .leaf (iP4 P0 I_r21_11 T_r21) = true := by decide +kernel
theorem bx_r21_11 {l Y x w1 w2 : ℝ} (M : MsgOk T_r21.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r21_11.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r21_11.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r21 l Y x w1 w2 :=
  int_sound ok_r21_11 w0_r21_11 w1_r21_11 w2_r21_11 w3_r21_11 k0_r21_11 k1_r21_11 k2_r21_11 k3_r21_11 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r21_12 : Iv := ⟨(5/8), (3/4), (34813/50000), (21173/20000), (4469/5000), (47001/100000), (28769/100000), (37469/100000), (11/16)⟩
theorem ok_r21_12 : okI P0 I_r21_12 = true := by decide +kernel
theorem w0_r21_12 : (iP1 P0 I_r21_12 T_r21).wf = true := by decide +kernel
theorem k0_r21_12 : check .leaf (iP1 P0 I_r21_12 T_r21) = true := by decide +kernel
theorem w1_r21_12 : (iP2 P0 I_r21_12 T_r21).wf = true := by decide +kernel
theorem k1_r21_12 : check .leaf (iP2 P0 I_r21_12 T_r21) = true := by decide +kernel
theorem w2_r21_12 : (iP3 P0 I_r21_12 T_r21).wf = true := by decide +kernel
theorem k2_r21_12 : check .leaf (iP3 P0 I_r21_12 T_r21) = true := by decide +kernel
theorem w3_r21_12 : (iP4 P0 I_r21_12 T_r21).wf = true := by decide +kernel
theorem k3_r21_12 : check .leaf (iP4 P0 I_r21_12 T_r21) = true := by decide +kernel
theorem bx_r21_12 {l Y x w1 w2 : ℝ} (M : MsgOk T_r21.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r21_12.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r21_12.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r21 l Y x w1 w2 :=
  int_sound ok_r21_12 w0_r21_12 w1_r21_12 w2_r21_12 w3_r21_12 k0_r21_12 k1_r21_12 k2_r21_12 k3_r21_12 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r21_13 : Iv := ⟨(3/4), (7/8), (15837/20000), (116197/100000), (19879/20000), (28769/100000), (6677/50000), (20763/100000), (13/16)⟩
theorem ok_r21_13 : okI P0 I_r21_13 = true := by decide +kernel
theorem w0_r21_13 : (iP1 P0 I_r21_13 T_r21).wf = true := by decide +kernel
theorem k0_r21_13 : check .leaf (iP1 P0 I_r21_13 T_r21) = true := by decide +kernel
theorem w1_r21_13 : (iP2 P0 I_r21_13 T_r21).wf = true := by decide +kernel
theorem k1_r21_13 : check .leaf (iP2 P0 I_r21_13 T_r21) = true := by decide +kernel
theorem w2_r21_13 : (iP3 P0 I_r21_13 T_r21).wf = true := by decide +kernel
theorem k2_r21_13 : check .leaf (iP3 P0 I_r21_13 T_r21) = true := by decide +kernel
theorem w3_r21_13 : (iP4 P0 I_r21_13 T_r21).wf = true := by decide +kernel
theorem k3_r21_13 : check .leaf (iP4 P0 I_r21_13 T_r21) = true := by decide +kernel
theorem bx_r21_13 {l Y x w1 w2 : ℝ} (M : MsgOk T_r21.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r21_13.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r21_13.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r21 l Y x w1 w2 :=
  int_sound ok_r21_13 w0_r21_13 w1_r21_13 w2_r21_13 w3_r21_13 k0_r21_13 k1_r21_13 k2_r21_13 k3_r21_13 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r21_14 : Iv := ⟨(7/8), (1), (8791/10000), (125561/100000), (108499/100000), (6677/50000), (0), (0), (1)⟩
theorem ok_r21_14 : okI P0 I_r21_14 = true := by decide +kernel
theorem w0_r21_14 : (iP1 P0 I_r21_14 T_r21).wf = true := by decide +kernel
theorem k0_r21_14 : check .leaf (iP1 P0 I_r21_14 T_r21) = true := by decide +kernel
theorem w1_r21_14 : (iP2 P0 I_r21_14 T_r21).wf = true := by decide +kernel
theorem k1_r21_14 : check .leaf (iP2 P0 I_r21_14 T_r21) = true := by decide +kernel
theorem w2_r21_14 : (iP3 P0 I_r21_14 T_r21).wf = true := by decide +kernel
theorem k2_r21_14 : check .leaf (iP3 P0 I_r21_14 T_r21) = true := by decide +kernel
theorem w3_r21_14 : (iP4 P0 I_r21_14 T_r21).wf = true := by decide +kernel
theorem k3_r21_14 : check .leaf (iP4 P0 I_r21_14 T_r21) = true := by decide +kernel
theorem bx_r21_14 {l Y x w1 w2 : ℝ} (M : MsgOk T_r21.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r21_14.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r21_14.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r21.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r21 l Y x w1 w2 :=
  int_sound ok_r21_14 w0_r21_14 w1_r21_14 w2_r21_14 w3_r21_14 k0_r21_14 k1_r21_14 k2_r21_14 k3_r21_14 M lo hi Y0 he0 he1 x0 x1 hr hw
end FPL.Disp.Mixed.Window
