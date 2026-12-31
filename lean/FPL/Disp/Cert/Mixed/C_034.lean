import FPL.Disp.Mixed.Data

/-!
# 5.6(b) (computation) on [1.61, 2.51], part 034

Kernel checks of cells of the certificate of `FPL/Disp/Mixed/Window.lean`: on each cell four polynomials are positive.

S is claimed, not established.
-/

namespace FPL.Disp.Mixed.Window
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
def I_a34_21 : Iv := ⟨(7/32), (1/4), (37199/100000), (1522/3125), (21559/50000), (151983/100000), (13863/10000), (145083/100000), (15/64)⟩
theorem ok_a34_21 : okI P2 I_a34_21 = true := by decide +kernel
theorem w0_a34_21 : (iP1 P2 I_a34_21 T_a34).wf = true := by decide +kernel
theorem k0_a34_21 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_a34_21 T_a34) = true := by decide +kernel
theorem w1_a34_21 : (iP2 P2 I_a34_21 T_a34).wf = true := by decide +kernel
theorem k1_a34_21 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_a34_21 T_a34) = true := by decide +kernel
theorem w2_a34_21 : (iP3 P2 I_a34_21 T_a34).wf = true := by decide +kernel
theorem k2_a34_21 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P2 I_a34_21 T_a34) = true := by decide +kernel
theorem w3_a34_21 : (iP4 P2 I_a34_21 T_a34).wf = true := by decide +kernel
theorem k3_a34_21 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P2 I_a34_21 T_a34) = true := by decide +kernel
theorem bx_a34_21 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_21.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_21.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_21 w0_a34_21 w1_a34_21 w2_a34_21 w3_a34_21 k0_a34_21 k1_a34_21 k2_a34_21 k3_a34_21 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_22 : Iv := ⟨(1/4), (3/8), (1353/4000), (28619/50000), (46217/100000), (13863/10000), (24521/25000), (58157/50000), (5/16)⟩
theorem ok_a34_22 : okI P1 I_a34_22 = true := by decide +kernel
theorem w0_a34_22 : (iP1 P1 I_a34_22 T_a34).wf = true := by decide +kernel
theorem k0_a34_22 : check (.cut 2 .leaf .leaf) (iP1 P1 I_a34_22 T_a34) = true := by decide +kernel
theorem w1_a34_22 : (iP2 P1 I_a34_22 T_a34).wf = true := by decide +kernel
theorem k1_a34_22 : check (.cut 2 .leaf .leaf) (iP2 P1 I_a34_22 T_a34) = true := by decide +kernel
theorem w2_a34_22 : (iP3 P1 I_a34_22 T_a34).wf = true := by decide +kernel
theorem k2_a34_22 : check .leaf (iP3 P1 I_a34_22 T_a34) = true := by decide +kernel
theorem w3_a34_22 : (iP4 P1 I_a34_22 T_a34).wf = true := by decide +kernel
theorem k3_a34_22 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P1 I_a34_22 T_a34) = true := by decide +kernel
theorem bx_a34_22 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_22.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_22.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_22 w0_a34_22 w1_a34_22 w2_a34_22 w3_a34_22 k0_a34_22 k1_a34_22 k2_a34_22 k3_a34_22 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_23 : Iv := ⟨(1/4), (9/32), (41541/100000), (53411/100000), (47653/100000), (13863/10000), (31713/25000), (66283/50000), (17/64)⟩
theorem ok_a34_23 : okI P2 I_a34_23 = true := by decide +kernel
theorem w0_a34_23 : (iP1 P2 I_a34_23 T_a34).wf = true := by decide +kernel
theorem k0_a34_23 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_a34_23 T_a34) = true := by decide +kernel
theorem w1_a34_23 : (iP2 P2 I_a34_23 T_a34).wf = true := by decide +kernel
theorem k1_a34_23 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_a34_23 T_a34) = true := by decide +kernel
theorem w2_a34_23 : (iP3 P2 I_a34_23 T_a34).wf = true := by decide +kernel
theorem k2_a34_23 : check (.cut 2 .leaf .leaf) (iP3 P2 I_a34_23 T_a34) = true := by decide +kernel
theorem w3_a34_23 : (iP4 P2 I_a34_23 T_a34).wf = true := by decide +kernel
theorem k3_a34_23 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P2 I_a34_23 T_a34) = true := by decide +kernel
theorem bx_a34_23 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_23.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_23.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_23 w0_a34_23 w1_a34_23 w2_a34_23 w3_a34_23 k0_a34_23 k1_a34_23 k2_a34_23 k3_a34_23 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_24 : Iv := ⟨(9/32), (5/16), (22851/50000), (26943/50000), (49879/100000), (31713/25000), (29079/25000), (30361/25000), (19/64)⟩
theorem ok_a34_24 : okI P3 I_a34_24 = true := by decide +kernel
theorem w0_a34_24 : (iP1 P3 I_a34_24 T_a34).wf = true := by decide +kernel
theorem k0_a34_24 : check (.cut 2 .leaf .leaf) (iP1 P3 I_a34_24 T_a34) = true := by decide +kernel
theorem w1_a34_24 : (iP2 P3 I_a34_24 T_a34).wf = true := by decide +kernel
theorem k1_a34_24 : check (.cut 2 .leaf .leaf) (iP2 P3 I_a34_24 T_a34) = true := by decide +kernel
theorem w2_a34_24 : (iP3 P3 I_a34_24 T_a34).wf = true := by decide +kernel
theorem k2_a34_24 : check (.cut 2 .leaf .leaf) (iP3 P3 I_a34_24 T_a34) = true := by decide +kernel
theorem w3_a34_24 : (iP4 P3 I_a34_24 T_a34).wf = true := by decide +kernel
theorem k3_a34_24 : check (.cut 2 .leaf .leaf) (iP4 P3 I_a34_24 T_a34) = true := by decide +kernel
theorem bx_a34_24 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_24.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_24.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_24 w0_a34_24 w1_a34_24 w2_a34_24 w3_a34_24 k0_a34_24 k1_a34_24 k2_a34_24 k3_a34_24 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_25 : Iv := ⟨(9/32), (19/64), (49631/100000), (13921/25000), (1647/3125), (31713/25000), (24289/20000), (124111/100000), (37/128)⟩
theorem ok_a34_25 : okI P4 I_a34_25 = true := by decide +kernel
theorem w0_a34_25 : (iP1 P4 I_a34_25 T_a34).wf = true := by decide +kernel
theorem k0_a34_25 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_a34_25 T_a34) = true := by decide +kernel
theorem w1_a34_25 : (iP2 P4 I_a34_25 T_a34).wf = true := by decide +kernel
theorem k1_a34_25 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P4 I_a34_25 T_a34) = true := by decide +kernel
theorem w2_a34_25 : (iP3 P4 I_a34_25 T_a34).wf = true := by decide +kernel
theorem k2_a34_25 : check (.cut 2 .leaf .leaf) (iP3 P4 I_a34_25 T_a34) = true := by decide +kernel
theorem w3_a34_25 : (iP4 P4 I_a34_25 T_a34).wf = true := by decide +kernel
theorem k3_a34_25 : check (.cut 2 .leaf .leaf) (iP4 P4 I_a34_25 T_a34) = true := by decide +kernel
theorem bx_a34_25 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_25.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_25.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_25 w0_a34_25 w1_a34_25 w2_a34_25 w3_a34_25 k0_a34_25 k1_a34_25 k2_a34_25 k3_a34_25 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_26 : Iv := ⟨(19/64), (5/16), (51781/100000), (28953/50000), (13723/25000), (24289/20000), (29079/25000), (59423/50000), (39/128)⟩
theorem ok_a34_26 : okI P4 I_a34_26 = true := by decide +kernel
theorem w0_a34_26 : (iP1 P4 I_a34_26 T_a34).wf = true := by decide +kernel
theorem k0_a34_26 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_a34_26 T_a34) = true := by decide +kernel
theorem w1_a34_26 : (iP2 P4 I_a34_26 T_a34).wf = true := by decide +kernel
theorem k1_a34_26 : check (.cut 2 .leaf .leaf) (iP2 P4 I_a34_26 T_a34) = true := by decide +kernel
theorem w2_a34_26 : (iP3 P4 I_a34_26 T_a34).wf = true := by decide +kernel
theorem k2_a34_26 : check (.cut 2 .leaf .leaf) (iP3 P4 I_a34_26 T_a34) = true := by decide +kernel
theorem w3_a34_26 : (iP4 P4 I_a34_26 T_a34).wf = true := by decide +kernel
theorem k3_a34_26 : check (.cut 2 .leaf .leaf) (iP4 P4 I_a34_26 T_a34) = true := by decide +kernel
theorem bx_a34_26 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_26.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_26.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_26 w0_a34_26 w1_a34_26 w2_a34_26 w3_a34_26 k0_a34_26 k1_a34_26 k2_a34_26 k3_a34_26 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_27 : Iv := ⟨(5/16), (11/32), (49697/100000), (57967/100000), (53919/100000), (29079/25000), (21357/20000), (22287/20000), (21/64)⟩
theorem ok_a34_27 : okI P3 I_a34_27 = true := by decide +kernel
theorem w0_a34_27 : (iP1 P3 I_a34_27 T_a34).wf = true := by decide +kernel
theorem k0_a34_27 : check (.cut 2 .leaf .leaf) (iP1 P3 I_a34_27 T_a34) = true := by decide +kernel
theorem w1_a34_27 : (iP2 P3 I_a34_27 T_a34).wf = true := by decide +kernel
theorem k1_a34_27 : check (.cut 2 .leaf .leaf) (iP2 P3 I_a34_27 T_a34) = true := by decide +kernel
theorem w2_a34_27 : (iP3 P3 I_a34_27 T_a34).wf = true := by decide +kernel
theorem k2_a34_27 : check .leaf (iP3 P3 I_a34_27 T_a34) = true := by decide +kernel
theorem w3_a34_27 : (iP4 P3 I_a34_27 T_a34).wf = true := by decide +kernel
theorem k3_a34_27 : check .leaf (iP4 P3 I_a34_27 T_a34) = true := by decide +kernel
theorem bx_a34_27 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_27.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_27.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_27 w0_a34_27 w1_a34_27 w2_a34_27 w3_a34_27 k0_a34_27 k1_a34_27 k2_a34_27 k3_a34_27 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_28 : Iv := ⟨(11/32), (3/8), (53539/100000), (61889/100000), (28901/50000), (21357/20000), (24521/25000), (51169/50000), (23/64)⟩
theorem ok_a34_28 : okI P3 I_a34_28 = true := by decide +kernel
theorem w0_a34_28 : (iP1 P3 I_a34_28 T_a34).wf = true := by decide +kernel
theorem k0_a34_28 : check (.cut 2 .leaf .leaf) (iP1 P3 I_a34_28 T_a34) = true := by decide +kernel
theorem w1_a34_28 : (iP2 P3 I_a34_28 T_a34).wf = true := by decide +kernel
theorem k1_a34_28 : check (.cut 2 .leaf .leaf) (iP2 P3 I_a34_28 T_a34) = true := by decide +kernel
theorem w2_a34_28 : (iP3 P3 I_a34_28 T_a34).wf = true := by decide +kernel
theorem k2_a34_28 : check .leaf (iP3 P3 I_a34_28 T_a34) = true := by decide +kernel
theorem w3_a34_28 : (iP4 P3 I_a34_28 T_a34).wf = true := by decide +kernel
theorem k3_a34_28 : check .leaf (iP4 P3 I_a34_28 T_a34) = true := by decide +kernel
theorem bx_a34_28 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_28.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_28.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_28 w0_a34_28 w1_a34_28 w2_a34_28 w3_a34_28 k0_a34_28 k1_a34_28 k2_a34_28 k3_a34_28 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_29 : Iv := ⟨(5/16), (21/64), (26943/50000), (751/1250), (7129/12500), (29079/25000), (111437/100000), (22769/20000), (41/128)⟩
theorem ok_a34_29 : okI P4 I_a34_29 = true := by decide +kernel
theorem w0_a34_29 : (iP1 P4 I_a34_29 T_a34).wf = true := by decide +kernel
theorem k0_a34_29 : check (.cut 2 .leaf .leaf) (iP1 P4 I_a34_29 T_a34) = true := by decide +kernel
theorem w1_a34_29 : (iP2 P4 I_a34_29 T_a34).wf = true := by decide +kernel
theorem k1_a34_29 : check (.cut 2 .leaf .leaf) (iP2 P4 I_a34_29 T_a34) = true := by decide +kernel
theorem w2_a34_29 : (iP3 P4 I_a34_29 T_a34).wf = true := by decide +kernel
theorem k2_a34_29 : check (.cut 2 .leaf .leaf) (iP3 P4 I_a34_29 T_a34) = true := by decide +kernel
theorem w3_a34_29 : (iP4 P4 I_a34_29 T_a34).wf = true := by decide +kernel
theorem k3_a34_29 : check (.cut 2 .leaf .leaf) (iP4 P4 I_a34_29 T_a34) = true := by decide +kernel
theorem bx_a34_29 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_29.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_29.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_29 w0_a34_29 w1_a34_29 w2_a34_29 w3_a34_29 k0_a34_29 k1_a34_29 k2_a34_29 k3_a34_29 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_30 : Iv := ⟨(21/64), (11/32), (55947/100000), (1944/3125), (7391/12500), (111437/100000), (21357/20000), (54541/50000), (43/128)⟩
theorem ok_a34_30 : okI P4 I_a34_30 = true := by decide +kernel
theorem w0_a34_30 : (iP1 P4 I_a34_30 T_a34).wf = true := by decide +kernel
theorem k0_a34_30 : check (.cut 2 .leaf .leaf) (iP1 P4 I_a34_30 T_a34) = true := by decide +kernel
theorem w1_a34_30 : (iP2 P4 I_a34_30 T_a34).wf = true := by decide +kernel
theorem k1_a34_30 : check (.cut 2 .leaf .leaf) (iP2 P4 I_a34_30 T_a34) = true := by decide +kernel
theorem w2_a34_30 : (iP3 P4 I_a34_30 T_a34).wf = true := by decide +kernel
theorem k2_a34_30 : check (.cut 2 .leaf .leaf) (iP3 P4 I_a34_30 T_a34) = true := by decide +kernel
theorem w3_a34_30 : (iP4 P4 I_a34_30 T_a34).wf = true := by decide +kernel
theorem k3_a34_30 : check (.cut 2 .leaf .leaf) (iP4 P4 I_a34_30 T_a34) = true := by decide +kernel
theorem bx_a34_30 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_30.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_30.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_30 w0_a34_30 w1_a34_30 w2_a34_30 w3_a34_30 k0_a34_30 k1_a34_30 k2_a34_30 k3_a34_30 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_31 : Iv := ⟨(11/32), (3/8), (57967/100000), (66333/100000), (62239/100000), (21357/20000), (24521/25000), (51169/50000), (23/64)⟩
theorem ok_a34_31 : okI P4 I_a34_31 = true := by decide +kernel
theorem w0_a34_31 : (iP1 P4 I_a34_31 T_a34).wf = true := by decide +kernel
theorem k0_a34_31 : check (.cut 2 .leaf .leaf) (iP1 P4 I_a34_31 T_a34) = true := by decide +kernel
theorem w1_a34_31 : (iP2 P4 I_a34_31 T_a34).wf = true := by decide +kernel
theorem k1_a34_31 : check (.cut 2 .leaf .leaf) (iP2 P4 I_a34_31 T_a34) = true := by decide +kernel
theorem w2_a34_31 : (iP3 P4 I_a34_31 T_a34).wf = true := by decide +kernel
theorem k2_a34_31 : check .leaf (iP3 P4 I_a34_31 T_a34) = true := by decide +kernel
theorem w3_a34_31 : (iP4 P4 I_a34_31 T_a34).wf = true := by decide +kernel
theorem k3_a34_31 : check .leaf (iP4 P4 I_a34_31 T_a34) = true := by decide +kernel
theorem bx_a34_31 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_31.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_31.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_31 w0_a34_31 w1_a34_31 w2_a34_31 w3_a34_31 k0_a34_31 k1_a34_31 k2_a34_31 k3_a34_31 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_32 : Iv := ⟨(3/8), (7/16), (23617/50000), (29467/50000), (6657/12500), (24521/25000), (82669/100000), (45039/50000), (13/32)⟩
theorem ok_a34_32 : okI P5 I_a34_32 = true := by decide +kernel
theorem w0_a34_32 : (iP1 P5 I_a34_32 T_a34).wf = true := by decide +kernel
theorem k0_a34_32 : check (.cut 2 .leaf .leaf) (iP1 P5 I_a34_32 T_a34) = true := by decide +kernel
theorem w1_a34_32 : (iP2 P5 I_a34_32 T_a34).wf = true := by decide +kernel
theorem k1_a34_32 : check .leaf (iP2 P5 I_a34_32 T_a34) = true := by decide +kernel
theorem w2_a34_32 : (iP3 P5 I_a34_32 T_a34).wf = true := by decide +kernel
theorem k2_a34_32 : check .leaf (iP3 P5 I_a34_32 T_a34) = true := by decide +kernel
theorem w3_a34_32 : (iP4 P5 I_a34_32 T_a34).wf = true := by decide +kernel
theorem k3_a34_32 : check .leaf (iP4 P5 I_a34_32 T_a34) = true := by decide +kernel
theorem bx_a34_32 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_32.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_32.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_32 w0_a34_32 w1_a34_32 w2_a34_32 w3_a34_32 k0_a34_32 k1_a34_32 k2_a34_32 k3_a34_32 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_33 : Iv := ⟨(3/8), (7/16), (52361/100000), (257/400), (14621/25000), (24521/25000), (82669/100000), (45039/50000), (13/32)⟩
theorem ok_a34_33 : okI P6 I_a34_33 = true := by decide +kernel
theorem w0_a34_33 : (iP1 P6 I_a34_33 T_a34).wf = true := by decide +kernel
theorem k0_a34_33 : check (.cut 2 .leaf .leaf) (iP1 P6 I_a34_33 T_a34) = true := by decide +kernel
theorem w1_a34_33 : (iP2 P6 I_a34_33 T_a34).wf = true := by decide +kernel
theorem k1_a34_33 : check .leaf (iP2 P6 I_a34_33 T_a34) = true := by decide +kernel
theorem w2_a34_33 : (iP3 P6 I_a34_33 T_a34).wf = true := by decide +kernel
theorem k2_a34_33 : check (.cut 2 .leaf .leaf) (iP3 P6 I_a34_33 T_a34) = true := by decide +kernel
theorem w3_a34_33 : (iP4 P6 I_a34_33 T_a34).wf = true := by decide +kernel
theorem k3_a34_33 : check (.cut 2 .leaf .leaf) (iP4 P6 I_a34_33 T_a34) = true := by decide +kernel
theorem bx_a34_33 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_33.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_33.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_33 w0_a34_33 w1_a34_33 w2_a34_33 w3_a34_33 k0_a34_33 k1_a34_33 k2_a34_33 k3_a34_33 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_34 : Iv := ⟨(7/16), (1/2), (53319/100000), (32551/50000), (11877/20000), (82669/100000), (13863/20000), (9471/12500), (15/32)⟩
theorem ok_a34_34 : okI P5 I_a34_34 = true := by decide +kernel
theorem w0_a34_34 : (iP1 P5 I_a34_34 T_a34).wf = true := by decide +kernel
theorem k0_a34_34 : check .leaf (iP1 P5 I_a34_34 T_a34) = true := by decide +kernel
theorem w1_a34_34 : (iP2 P5 I_a34_34 T_a34).wf = true := by decide +kernel
theorem k1_a34_34 : check .leaf (iP2 P5 I_a34_34 T_a34) = true := by decide +kernel
theorem w2_a34_34 : (iP3 P5 I_a34_34 T_a34).wf = true := by decide +kernel
theorem k2_a34_34 : check .leaf (iP3 P5 I_a34_34 T_a34) = true := by decide +kernel
theorem w3_a34_34 : (iP4 P5 I_a34_34 T_a34).wf = true := by decide +kernel
theorem k3_a34_34 : check .leaf (iP4 P5 I_a34_34 T_a34) = true := by decide +kernel
theorem bx_a34_34 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_34.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_34.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_34 w0_a34_34 w1_a34_34 w2_a34_34 w3_a34_34 k0_a34_34 k1_a34_34 k2_a34_34 k3_a34_34 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_35 : Iv := ⟨(7/16), (15/32), (29467/50000), (3379/5000), (7919/12500), (82669/100000), (75769/100000), (39579/50000), (29/64)⟩
theorem ok_a34_35 : okI P6 I_a34_35 = true := by decide +kernel
theorem w0_a34_35 : (iP1 P6 I_a34_35 T_a34).wf = true := by decide +kernel
theorem k0_a34_35 : check .leaf (iP1 P6 I_a34_35 T_a34) = true := by decide +kernel
theorem w1_a34_35 : (iP2 P6 I_a34_35 T_a34).wf = true := by decide +kernel
theorem k1_a34_35 : check .leaf (iP2 P6 I_a34_35 T_a34) = true := by decide +kernel
theorem w2_a34_35 : (iP3 P6 I_a34_35 T_a34).wf = true := by decide +kernel
theorem k2_a34_35 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P6 I_a34_35 T_a34) = true := by decide +kernel
theorem w3_a34_35 : (iP4 P6 I_a34_35 T_a34).wf = true := by decide +kernel
theorem k3_a34_35 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P6 I_a34_35 T_a34) = true := by decide +kernel
theorem bx_a34_35 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_35.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_35.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_35 w0_a34_35 w1_a34_35 w2_a34_35 w3_a34_35 k0_a34_35 k1_a34_35 k2_a34_35 k3_a34_35 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_36 : Iv := ⟨(15/32), (1/2), (12413/20000), (70803/100000), (66531/100000), (75769/100000), (13863/20000), (72489/100000), (31/64)⟩
theorem ok_a34_36 : okI P6 I_a34_36 = true := by decide +kernel
theorem w0_a34_36 : (iP1 P6 I_a34_36 T_a34).wf = true := by decide +kernel
theorem k0_a34_36 : check .leaf (iP1 P6 I_a34_36 T_a34) = true := by decide +kernel
theorem w1_a34_36 : (iP2 P6 I_a34_36 T_a34).wf = true := by decide +kernel
theorem k1_a34_36 : check .leaf (iP2 P6 I_a34_36 T_a34) = true := by decide +kernel
theorem w2_a34_36 : (iP3 P6 I_a34_36 T_a34).wf = true := by decide +kernel
theorem k2_a34_36 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf)))) (iP3 P6 I_a34_36 T_a34) = true := by decide +kernel
theorem w3_a34_36 : (iP4 P6 I_a34_36 T_a34).wf = true := by decide +kernel
theorem k3_a34_36 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf)))) (iP4 P6 I_a34_36 T_a34) = true := by decide +kernel
theorem bx_a34_36 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_36.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_36.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_36 w0_a34_36 w1_a34_36 w2_a34_36 w3_a34_36 k0_a34_36 k1_a34_36 k2_a34_36 k3_a34_36 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_37 : Iv := ⟨(3/8), (13/32), (28619/50000), (1977/3125), (30149/50000), (24521/25000), (90079/100000), (47/50), (25/64)⟩
theorem ok_a34_37 : okI P11 I_a34_37 = true := by decide +kernel
theorem w0_a34_37 : (iP1 P11 I_a34_37 T_a34).wf = true := by decide +kernel
theorem k0_a34_37 : check (.cut 2 .leaf .leaf) (iP1 P11 I_a34_37 T_a34) = true := by decide +kernel
theorem w1_a34_37 : (iP2 P11 I_a34_37 T_a34).wf = true := by decide +kernel
theorem k1_a34_37 : check (.cut 2 .leaf .leaf) (iP2 P11 I_a34_37 T_a34) = true := by decide +kernel
theorem w2_a34_37 : (iP3 P11 I_a34_37 T_a34).wf = true := by decide +kernel
theorem k2_a34_37 : check .leaf (iP3 P11 I_a34_37 T_a34) = true := by decide +kernel
theorem w3_a34_37 : (iP4 P11 I_a34_37 T_a34).wf = true := by decide +kernel
theorem k3_a34_37 : check .leaf (iP4 P11 I_a34_37 T_a34) = true := by decide +kernel
theorem bx_a34_37 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_37.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_37.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_37 w0_a34_37 w1_a34_37 w2_a34_37 w3_a34_37 k0_a34_37 k1_a34_37 k2_a34_37 k3_a34_37 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_38 : Iv := ⟨(3/8), (13/32), (59591/100000), (32831/50000), (31337/50000), (24521/25000), (90079/100000), (47/50), (25/64)⟩
theorem ok_a34_38 : okI P12 I_a34_38 = true := by decide +kernel
theorem w0_a34_38 : (iP1 P12 I_a34_38 T_a34).wf = true := by decide +kernel
theorem k0_a34_38 : check (.cut 2 .leaf .leaf) (iP1 P12 I_a34_38 T_a34) = true := by decide +kernel
theorem w1_a34_38 : (iP2 P12 I_a34_38 T_a34).wf = true := by decide +kernel
theorem k1_a34_38 : check (.cut 2 .leaf .leaf) (iP2 P12 I_a34_38 T_a34) = true := by decide +kernel
theorem w2_a34_38 : (iP3 P12 I_a34_38 T_a34).wf = true := by decide +kernel
theorem k2_a34_38 : check .leaf (iP3 P12 I_a34_38 T_a34) = true := by decide +kernel
theorem w3_a34_38 : (iP4 P12 I_a34_38 T_a34).wf = true := by decide +kernel
theorem k3_a34_38 : check .leaf (iP4 P12 I_a34_38 T_a34) = true := by decide +kernel
theorem bx_a34_38 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P12.lo:ℝ) ≤ l) (hi : l ≤ (P12.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_38.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_38.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_38 w0_a34_38 w1_a34_38 w2_a34_38 w3_a34_38 k0_a34_38 k1_a34_38 k2_a34_38 k3_a34_38 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_39 : Iv := ⟨(13/32), (7/16), (30403/50000), (33403/50000), (15963/25000), (90079/100000), (82669/100000), (2697/3125), (27/64)⟩
theorem ok_a34_39 : okI P11 I_a34_39 = true := by decide +kernel
theorem w0_a34_39 : (iP1 P11 I_a34_39 T_a34).wf = true := by decide +kernel
theorem k0_a34_39 : check (.cut 2 .leaf .leaf) (iP1 P11 I_a34_39 T_a34) = true := by decide +kernel
theorem w1_a34_39 : (iP2 P11 I_a34_39 T_a34).wf = true := by decide +kernel
theorem k1_a34_39 : check .leaf (iP2 P11 I_a34_39 T_a34) = true := by decide +kernel
theorem w2_a34_39 : (iP3 P11 I_a34_39 T_a34).wf = true := by decide +kernel
theorem k2_a34_39 : check .leaf (iP3 P11 I_a34_39 T_a34) = true := by decide +kernel
theorem w3_a34_39 : (iP4 P11 I_a34_39 T_a34).wf = true := by decide +kernel
theorem k3_a34_39 : check .leaf (iP4 P11 I_a34_39 T_a34) = true := by decide +kernel
theorem bx_a34_39 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_39.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_39.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_39 w0_a34_39 w1_a34_39 w2_a34_39 w3_a34_39 k0_a34_39 k1_a34_39 k2_a34_39 k3_a34_39 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_40 : Iv := ⟨(13/32), (7/16), (1977/3125), (34649/50000), (8291/12500), (90079/100000), (82669/100000), (2697/3125), (27/64)⟩
theorem ok_a34_40 : okI P12 I_a34_40 = true := by decide +kernel
theorem w0_a34_40 : (iP1 P12 I_a34_40 T_a34).wf = true := by decide +kernel
theorem k0_a34_40 : check (.cut 2 .leaf .leaf) (iP1 P12 I_a34_40 T_a34) = true := by decide +kernel
theorem w1_a34_40 : (iP2 P12 I_a34_40 T_a34).wf = true := by decide +kernel
theorem k1_a34_40 : check .leaf (iP2 P12 I_a34_40 T_a34) = true := by decide +kernel
theorem w2_a34_40 : (iP3 P12 I_a34_40 T_a34).wf = true := by decide +kernel
theorem k2_a34_40 : check .leaf (iP3 P12 I_a34_40 T_a34) = true := by decide +kernel
theorem w3_a34_40 : (iP4 P12 I_a34_40 T_a34).wf = true := by decide +kernel
theorem k3_a34_40 : check .leaf (iP4 P12 I_a34_40 T_a34) = true := by decide +kernel
theorem bx_a34_40 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P12.lo:ℝ) ≤ l) (hi : l ≤ (P12.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_40.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_40.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_40 w0_a34_40 w1_a34_40 w2_a34_40 w3_a34_40 k0_a34_40 k1_a34_40 k2_a34_40 k3_a34_40 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_41 : Iv := ⟨(3/8), (13/32), (61889/100000), (35147/50000), (66181/100000), (24521/25000), (90079/100000), (47/50), (25/64)⟩
theorem ok_a34_41 : okI P4 I_a34_41 = true := by decide +kernel
theorem w0_a34_41 : (iP1 P4 I_a34_41 T_a34).wf = true := by decide +kernel
theorem k0_a34_41 : check (.cut 2 .leaf .leaf) (iP1 P4 I_a34_41 T_a34) = true := by decide +kernel
theorem w1_a34_41 : (iP2 P4 I_a34_41 T_a34).wf = true := by decide +kernel
theorem k1_a34_41 : check (.cut 2 .leaf .leaf) (iP2 P4 I_a34_41 T_a34) = true := by decide +kernel
theorem w2_a34_41 : (iP3 P4 I_a34_41 T_a34).wf = true := by decide +kernel
theorem k2_a34_41 : check .leaf (iP3 P4 I_a34_41 T_a34) = true := by decide +kernel
theorem w3_a34_41 : (iP4 P4 I_a34_41 T_a34).wf = true := by decide +kernel
theorem k3_a34_41 : check .leaf (iP4 P4 I_a34_41 T_a34) = true := by decide +kernel
theorem bx_a34_41 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_41.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_41.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_41 w0_a34_41 w1_a34_41 w2_a34_41 w3_a34_41 k0_a34_41 k1_a34_41 k2_a34_41 k3_a34_41 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_42 : Iv := ⟨(13/32), (7/16), (32831/50000), (7173/10000), (68743/100000), (90079/100000), (82669/100000), (2697/3125), (27/64)⟩
theorem ok_a34_42 : okI P13 I_a34_42 = true := by decide +kernel
theorem w0_a34_42 : (iP1 P13 I_a34_42 T_a34).wf = true := by decide +kernel
theorem k0_a34_42 : check (.cut 2 .leaf .leaf) (iP1 P13 I_a34_42 T_a34) = true := by decide +kernel
theorem w1_a34_42 : (iP2 P13 I_a34_42 T_a34).wf = true := by decide +kernel
theorem k1_a34_42 : check .leaf (iP2 P13 I_a34_42 T_a34) = true := by decide +kernel
theorem w2_a34_42 : (iP3 P13 I_a34_42 T_a34).wf = true := by decide +kernel
theorem k2_a34_42 : check .leaf (iP3 P13 I_a34_42 T_a34) = true := by decide +kernel
theorem w3_a34_42 : (iP4 P13 I_a34_42 T_a34).wf = true := by decide +kernel
theorem k3_a34_42 : check .leaf (iP4 P13 I_a34_42 T_a34) = true := by decide +kernel
theorem bx_a34_42 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P13.lo:ℝ) ≤ l) (hi : l ≤ (P13.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_42.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_42.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_42 w0_a34_42 w1_a34_42 w2_a34_42 w3_a34_42 k0_a34_42 k1_a34_42 k2_a34_42 k3_a34_42 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_43 : Iv := ⟨(13/32), (7/16), (13601/20000), (9263/12500), (35551/50000), (90079/100000), (82669/100000), (2697/3125), (27/64)⟩
theorem ok_a34_43 : okI P14 I_a34_43 = true := by decide +kernel
theorem w0_a34_43 : (iP1 P14 I_a34_43 T_a34).wf = true := by decide +kernel
theorem k0_a34_43 : check (.cut 2 .leaf .leaf) (iP1 P14 I_a34_43 T_a34) = true := by decide +kernel
theorem w1_a34_43 : (iP2 P14 I_a34_43 T_a34).wf = true := by decide +kernel
theorem k1_a34_43 : check (.cut 2 .leaf .leaf) (iP2 P14 I_a34_43 T_a34) = true := by decide +kernel
theorem w2_a34_43 : (iP3 P14 I_a34_43 T_a34).wf = true := by decide +kernel
theorem k2_a34_43 : check .leaf (iP3 P14 I_a34_43 T_a34) = true := by decide +kernel
theorem w3_a34_43 : (iP4 P14 I_a34_43 T_a34).wf = true := by decide +kernel
theorem k3_a34_43 : check .leaf (iP4 P14 I_a34_43 T_a34) = true := by decide +kernel
theorem bx_a34_43 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P14.lo:ℝ) ≤ l) (hi : l ≤ (P14.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_43.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_43.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_43 w0_a34_43 w1_a34_43 w2_a34_43 w3_a34_43 k0_a34_43 k1_a34_43 k2_a34_43 k3_a34_43 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_44 : Iv := ⟨(7/16), (15/32), (257/400), (72807/100000), (34311/50000), (82669/100000), (75769/100000), (39579/50000), (29/64)⟩
theorem ok_a34_44 : okI P3 I_a34_44 = true := by decide +kernel
theorem w0_a34_44 : (iP1 P3 I_a34_44 T_a34).wf = true := by decide +kernel
theorem k0_a34_44 : check .leaf (iP1 P3 I_a34_44 T_a34) = true := by decide +kernel
theorem w1_a34_44 : (iP2 P3 I_a34_44 T_a34).wf = true := by decide +kernel
theorem k1_a34_44 : check .leaf (iP2 P3 I_a34_44 T_a34) = true := by decide +kernel
theorem w2_a34_44 : (iP3 P3 I_a34_44 T_a34).wf = true := by decide +kernel
theorem k2_a34_44 : check (.cut 2 .leaf .leaf) (iP3 P3 I_a34_44 T_a34) = true := by decide +kernel
theorem w3_a34_44 : (iP4 P3 I_a34_44 T_a34).wf = true := by decide +kernel
theorem k3_a34_44 : check (.cut 2 .leaf .leaf) (iP4 P3 I_a34_44 T_a34) = true := by decide +kernel
theorem bx_a34_44 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_44.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_44.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_44 w0_a34_44 w1_a34_44 w2_a34_44 w3_a34_44 k0_a34_44 k1_a34_44 k2_a34_44 k3_a34_44 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_45 : Iv := ⟨(15/32), (1/2), (3379/5000), (76197/100000), (71983/100000), (75769/100000), (13863/20000), (72489/100000), (31/64)⟩
theorem ok_a34_45 : okI P3 I_a34_45 = true := by decide +kernel
theorem w0_a34_45 : (iP1 P3 I_a34_45 T_a34).wf = true := by decide +kernel
theorem k0_a34_45 : check .leaf (iP1 P3 I_a34_45 T_a34) = true := by decide +kernel
theorem w1_a34_45 : (iP2 P3 I_a34_45 T_a34).wf = true := by decide +kernel
theorem k1_a34_45 : check .leaf (iP2 P3 I_a34_45 T_a34) = true := by decide +kernel
theorem w2_a34_45 : (iP3 P3 I_a34_45 T_a34).wf = true := by decide +kernel
theorem k2_a34_45 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P3 I_a34_45 T_a34) = true := by decide +kernel
theorem w3_a34_45 : (iP4 P3 I_a34_45 T_a34).wf = true := by decide +kernel
theorem k3_a34_45 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P3 I_a34_45 T_a34) = true := by decide +kernel
theorem bx_a34_45 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_45.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_45.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_45 w0_a34_45 w1_a34_45 w2_a34_45 w3_a34_45 k0_a34_45 k1_a34_45 k2_a34_45 k3_a34_45 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_46 : Iv := ⟨(7/16), (15/32), (34649/50000), (75321/100000), (72357/100000), (82669/100000), (75769/100000), (39579/50000), (29/64)⟩
theorem ok_a34_46 : okI P13 I_a34_46 = true := by decide +kernel
theorem w0_a34_46 : (iP1 P13 I_a34_46 T_a34).wf = true := by decide +kernel
theorem k0_a34_46 : check .leaf (iP1 P13 I_a34_46 T_a34) = true := by decide +kernel
theorem w1_a34_46 : (iP2 P13 I_a34_46 T_a34).wf = true := by decide +kernel
theorem k1_a34_46 : check .leaf (iP2 P13 I_a34_46 T_a34) = true := by decide +kernel
theorem w2_a34_46 : (iP3 P13 I_a34_46 T_a34).wf = true := by decide +kernel
theorem k2_a34_46 : check .leaf (iP3 P13 I_a34_46 T_a34) = true := by decide +kernel
theorem w3_a34_46 : (iP4 P13 I_a34_46 T_a34).wf = true := by decide +kernel
theorem k3_a34_46 : check .leaf (iP4 P13 I_a34_46 T_a34) = true := by decide +kernel
theorem bx_a34_46 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P13.lo:ℝ) ≤ l) (hi : l ≤ (P13.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_46.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_46.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_46 w0_a34_46 w1_a34_46 w2_a34_46 w3_a34_46 k0_a34_46 k1_a34_46 k2_a34_46 k3_a34_46 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_47 : Iv := ⟨(7/16), (15/32), (7173/10000), (38887/50000), (74799/100000), (82669/100000), (75769/100000), (39579/50000), (29/64)⟩
theorem ok_a34_47 : okI P14 I_a34_47 = true := by decide +kernel
theorem w0_a34_47 : (iP1 P14 I_a34_47 T_a34).wf = true := by decide +kernel
theorem k0_a34_47 : check (.cut 2 .leaf .leaf) (iP1 P14 I_a34_47 T_a34) = true := by decide +kernel
theorem w1_a34_47 : (iP2 P14 I_a34_47 T_a34).wf = true := by decide +kernel
theorem k1_a34_47 : check .leaf (iP2 P14 I_a34_47 T_a34) = true := by decide +kernel
theorem w2_a34_47 : (iP3 P14 I_a34_47 T_a34).wf = true := by decide +kernel
theorem k2_a34_47 : check .leaf (iP3 P14 I_a34_47 T_a34) = true := by decide +kernel
theorem w3_a34_47 : (iP4 P14 I_a34_47 T_a34).wf = true := by decide +kernel
theorem k3_a34_47 : check .leaf (iP4 P14 I_a34_47 T_a34) = true := by decide +kernel
theorem bx_a34_47 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P14.lo:ℝ) ≤ l) (hi : l ≤ (P14.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_47.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_47.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_47 w0_a34_47 w1_a34_47 w2_a34_47 w3_a34_47 k0_a34_47 k1_a34_47 k2_a34_47 k3_a34_47 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_48 : Iv := ⟨(15/32), (1/2), (72807/100000), (40657/50000), (2411/3125), (75769/100000), (13863/20000), (72489/100000), (31/64)⟩
theorem ok_a34_48 : okI P4 I_a34_48 = true := by decide +kernel
theorem w0_a34_48 : (iP1 P4 I_a34_48 T_a34).wf = true := by decide +kernel
theorem k0_a34_48 : check .leaf (iP1 P4 I_a34_48 T_a34) = true := by decide +kernel
theorem w1_a34_48 : (iP2 P4 I_a34_48 T_a34).wf = true := by decide +kernel
theorem k1_a34_48 : check .leaf (iP2 P4 I_a34_48 T_a34) = true := by decide +kernel
theorem w2_a34_48 : (iP3 P4 I_a34_48 T_a34).wf = true := by decide +kernel
theorem k2_a34_48 : check .leaf (iP3 P4 I_a34_48 T_a34) = true := by decide +kernel
theorem w3_a34_48 : (iP4 P4 I_a34_48 T_a34).wf = true := by decide +kernel
theorem k3_a34_48 : check .leaf (iP4 P4 I_a34_48 T_a34) = true := by decide +kernel
theorem bx_a34_48 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_48.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_48.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_48 w0_a34_48 w1_a34_48 w2_a34_48 w3_a34_48 k0_a34_48 k1_a34_48 k2_a34_48 k3_a34_48 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_49 : Iv := ⟨(1/2), (5/8), (11811/20000), (76401/100000), (13621/20000), (13863/20000), (47001/100000), (1798/3125), (9/16)⟩
theorem ok_a34_49 : okI P5 I_a34_49 = true := by decide +kernel
theorem w0_a34_49 : (iP1 P5 I_a34_49 T_a34).wf = true := by decide +kernel
theorem k0_a34_49 : check .leaf (iP1 P5 I_a34_49 T_a34) = true := by decide +kernel
theorem w1_a34_49 : (iP2 P5 I_a34_49 T_a34).wf = true := by decide +kernel
theorem k1_a34_49 : check .leaf (iP2 P5 I_a34_49 T_a34) = true := by decide +kernel
theorem w2_a34_49 : (iP3 P5 I_a34_49 T_a34).wf = true := by decide +kernel
theorem k2_a34_49 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P5 I_a34_49 T_a34) = true := by decide +kernel
theorem w3_a34_49 : (iP4 P5 I_a34_49 T_a34).wf = true := by decide +kernel
theorem k3_a34_49 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P5 I_a34_49 T_a34) = true := by decide +kernel
theorem bx_a34_49 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_49.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_49.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_49 w0_a34_49 w1_a34_49 w2_a34_49 w3_a34_49 k0_a34_49 k1_a34_49 k2_a34_49 k3_a34_49 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_50 : Iv := ⟨(1/2), (17/32), (32551/50000), (7103/10000), (68111/100000), (13863/20000), (63253/100000), (66237/100000), (33/64)⟩
theorem ok_a34_50 : okI P7 I_a34_50 = true := by decide +kernel
theorem w0_a34_50 : (iP1 P7 I_a34_50 T_a34).wf = true := by decide +kernel
theorem k0_a34_50 : check .leaf (iP1 P7 I_a34_50 T_a34) = true := by decide +kernel
theorem w1_a34_50 : (iP2 P7 I_a34_50 T_a34).wf = true := by decide +kernel
theorem k1_a34_50 : check .leaf (iP2 P7 I_a34_50 T_a34) = true := by decide +kernel
theorem w2_a34_50 : (iP3 P7 I_a34_50 T_a34).wf = true := by decide +kernel
theorem k2_a34_50 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P7 I_a34_50 T_a34) = true := by decide +kernel
theorem w3_a34_50 : (iP4 P7 I_a34_50 T_a34).wf = true := by decide +kernel
theorem k3_a34_50 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P7 I_a34_50 T_a34) = true := by decide +kernel
theorem bx_a34_50 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P7.lo:ℝ) ≤ l) (hi : l ≤ (P7.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_50.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_50.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_50 w0_a34_50 w1_a34_50 w2_a34_50 w3_a34_50 k0_a34_50 k1_a34_50 k2_a34_50 k3_a34_50 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_51 : Iv := ⟨(1/2), (17/32), (67993/100000), (2957/4000), (17751/25000), (13863/20000), (63253/100000), (66237/100000), (33/64)⟩
theorem ok_a34_51 : okI P8 I_a34_51 = true := by decide +kernel
theorem w0_a34_51 : (iP1 P8 I_a34_51 T_a34).wf = true := by decide +kernel
theorem k0_a34_51 : check .leaf (iP1 P8 I_a34_51 T_a34) = true := by decide +kernel
theorem w1_a34_51 : (iP2 P8 I_a34_51 T_a34).wf = true := by decide +kernel
theorem k1_a34_51 : check .leaf (iP2 P8 I_a34_51 T_a34) = true := by decide +kernel
theorem w2_a34_51 : (iP3 P8 I_a34_51 T_a34).wf = true := by decide +kernel
theorem k2_a34_51 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP3 P8 I_a34_51 T_a34) = true := by decide +kernel
theorem w3_a34_51 : (iP4 P8 I_a34_51 T_a34).wf = true := by decide +kernel
theorem k3_a34_51 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP4 P8 I_a34_51 T_a34) = true := by decide +kernel
theorem bx_a34_51 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_51.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_51.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_51 w0_a34_51 w1_a34_51 w2_a34_51 w3_a34_51 k0_a34_51 k1_a34_51 k2_a34_51 k3_a34_51 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_52 : Iv := ⟨(17/32), (9/16), (4253/6250), (73977/100000), (35529/50000), (63253/100000), (57537/100000), (60353/100000), (35/64)⟩
theorem ok_a34_52 : okI P7 I_a34_52 = true := by decide +kernel
theorem w0_a34_52 : (iP1 P7 I_a34_52 T_a34).wf = true := by decide +kernel
theorem k0_a34_52 : check .leaf (iP1 P7 I_a34_52 T_a34) = true := by decide +kernel
theorem w1_a34_52 : (iP2 P7 I_a34_52 T_a34).wf = true := by decide +kernel
theorem k1_a34_52 : check .leaf (iP2 P7 I_a34_52 T_a34) = true := by decide +kernel
theorem w2_a34_52 : (iP3 P7 I_a34_52 T_a34).wf = true := by decide +kernel
theorem k2_a34_52 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P7 I_a34_52 T_a34) = true := by decide +kernel
theorem w3_a34_52 : (iP4 P7 I_a34_52 T_a34).wf = true := by decide +kernel
theorem k3_a34_52 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P7 I_a34_52 T_a34) = true := by decide +kernel
theorem bx_a34_52 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P7.lo:ℝ) ≤ l) (hi : l ≤ (P7.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_52.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_52.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_52 w0_a34_52 w1_a34_52 w2_a34_52 w3_a34_52 k0_a34_52 k1_a34_52 k2_a34_52 k3_a34_52 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_53 : Iv := ⟨(17/32), (9/16), (7103/10000), (9619/12500), (18509/25000), (63253/100000), (57537/100000), (60353/100000), (35/64)⟩
theorem ok_a34_53 : okI P8 I_a34_53 = true := by decide +kernel
theorem w0_a34_53 : (iP1 P8 I_a34_53 T_a34).wf = true := by decide +kernel
theorem k0_a34_53 : check .leaf (iP1 P8 I_a34_53 T_a34) = true := by decide +kernel
theorem w1_a34_53 : (iP2 P8 I_a34_53 T_a34).wf = true := by decide +kernel
theorem k1_a34_53 : check .leaf (iP2 P8 I_a34_53 T_a34) = true := by decide +kernel
theorem w2_a34_53 : (iP3 P8 I_a34_53 T_a34).wf = true := by decide +kernel
theorem k2_a34_53 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP3 P8 I_a34_53 T_a34) = true := by decide +kernel
theorem w3_a34_53 : (iP4 P8 I_a34_53 T_a34).wf = true := by decide +kernel
theorem k3_a34_53 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP4 P8 I_a34_53 T_a34) = true := by decide +kernel
theorem bx_a34_53 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_53.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_53.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_53 w0_a34_53 w1_a34_53 w2_a34_53 w3_a34_53 k0_a34_53 k1_a34_53 k2_a34_53 k3_a34_53 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_54 : Iv := ⟨(9/16), (5/8), (70911/100000), (79623/100000), (75363/100000), (57537/100000), (47001/100000), (52129/100000), (19/32)⟩
theorem ok_a34_54 : okI P7 I_a34_54 = true := by decide +kernel
theorem w0_a34_54 : (iP1 P7 I_a34_54 T_a34).wf = true := by decide +kernel
theorem k0_a34_54 : check .leaf (iP1 P7 I_a34_54 T_a34) = true := by decide +kernel
theorem w1_a34_54 : (iP2 P7 I_a34_54 T_a34).wf = true := by decide +kernel
theorem k1_a34_54 : check .leaf (iP2 P7 I_a34_54 T_a34) = true := by decide +kernel
theorem w2_a34_54 : (iP3 P7 I_a34_54 T_a34).wf = true := by decide +kernel
theorem k2_a34_54 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P7 I_a34_54 T_a34) = true := by decide +kernel
theorem w3_a34_54 : (iP4 P7 I_a34_54 T_a34).wf = true := by decide +kernel
theorem k3_a34_54 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P7 I_a34_54 T_a34) = true := by decide +kernel
theorem bx_a34_54 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P7.lo:ℝ) ≤ l) (hi : l ≤ (P7.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_54.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_54.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_54 w0_a34_54 w1_a34_54 w2_a34_54 w3_a34_54 k0_a34_54 k1_a34_54 k2_a34_54 k3_a34_54 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a34_55 : Iv := ⟨(9/16), (19/32), (73977/100000), (79891/100000), (76979/100000), (57537/100000), (5213/10000), (13699/25000), (37/64)⟩
theorem ok_a34_55 : okI P8 I_a34_55 = true := by decide +kernel
theorem w0_a34_55 : (iP1 P8 I_a34_55 T_a34).wf = true := by decide +kernel
theorem k0_a34_55 : check .leaf (iP1 P8 I_a34_55 T_a34) = true := by decide +kernel
theorem w1_a34_55 : (iP2 P8 I_a34_55 T_a34).wf = true := by decide +kernel
theorem k1_a34_55 : check .leaf (iP2 P8 I_a34_55 T_a34) = true := by decide +kernel
theorem w2_a34_55 : (iP3 P8 I_a34_55 T_a34).wf = true := by decide +kernel
theorem k2_a34_55 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP3 P8 I_a34_55 T_a34) = true := by decide +kernel
theorem w3_a34_55 : (iP4 P8 I_a34_55 T_a34).wf = true := by decide +kernel
theorem k3_a34_55 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP4 P8 I_a34_55 T_a34) = true := by decide +kernel
theorem bx_a34_55 {l Y x w1 w2 : ℝ} (M : MsgOk T_a34.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a34_55.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a34_55.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a34 l Y x w1 w2 :=
  int_sound ok_a34_55 w0_a34_55 w1_a34_55 w2_a34_55 w3_a34_55 k0_a34_55 k1_a34_55 k2_a34_55 k3_a34_55 M lo hi Y0 he0 he1 x0 x1 hr hw
end FPL.Disp.Mixed.Window
