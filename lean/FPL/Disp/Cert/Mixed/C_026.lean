import FPL.Disp.Mixed.Data

/-!
# 5.6(b) (computation) on [1.61, 2.51], part 026

Kernel checks of cells of the certificate of `FPL/Disp/Mixed/Window.lean`: on each cell four polynomials are positive.

S is claimed, not established.
-/

namespace FPL.Disp.Mixed.Window
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
def I_c23_13 : Iv := ⟨(5/16), (3/8), (20377/50000), (28619/50000), (49337/100000), (29079/25000), (24521/25000), (106783/100000), (11/32)⟩
theorem ok_c23_13 : okI P1 I_c23_13 = true := by decide +kernel
theorem w0_c23_13 : (iP1 P1 I_c23_13 T_c23).wf = true := by decide +kernel
theorem k0_c23_13 : check (.cut 2 .leaf .leaf) (iP1 P1 I_c23_13 T_c23) = true := by decide +kernel
theorem w1_c23_13 : (iP2 P1 I_c23_13 T_c23).wf = true := by decide +kernel
theorem k1_c23_13 : check (.cut 2 .leaf .leaf) (iP2 P1 I_c23_13 T_c23) = true := by decide +kernel
theorem w2_c23_13 : (iP3 P1 I_c23_13 T_c23).wf = true := by decide +kernel
theorem k2_c23_13 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P1 I_c23_13 T_c23) = true := by decide +kernel
theorem w3_c23_13 : (iP4 P1 I_c23_13 T_c23).wf = true := by decide +kernel
theorem k3_c23_13 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P1 I_c23_13 T_c23) = true := by decide +kernel
theorem bx_c23_13 {l Y x w1 w2 : ℝ} (M : MsgOk T_c23.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c23_13.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c23_13.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c23.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c23 l Y x w1 w2 :=
  int_sound ok_c23_13 w0_c23_13 w1_c23_13 w2_c23_13 w3_c23_13 k0_c23_13 k1_c23_13 k2_c23_13 k3_c23_13 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c23_14 : Iv := ⟨(1/4), (3/8), (41541/100000), (66333/100000), (3419/6250), (13863/10000), (24521/25000), (58157/50000), (5/16)⟩
theorem ok_c23_14 : okI P2 I_c23_14 = true := by decide +kernel
theorem w0_c23_14 : (iP1 P2 I_c23_14 T_c23).wf = true := by decide +kernel
theorem k0_c23_14 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_c23_14 T_c23) = true := by decide +kernel
theorem w1_c23_14 : (iP2 P2 I_c23_14 T_c23).wf = true := by decide +kernel
theorem k1_c23_14 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_c23_14 T_c23) = true := by decide +kernel
theorem w2_c23_14 : (iP3 P2 I_c23_14 T_c23).wf = true := by decide +kernel
theorem k2_c23_14 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P2 I_c23_14 T_c23) = true := by decide +kernel
theorem w3_c23_14 : (iP4 P2 I_c23_14 T_c23).wf = true := by decide +kernel
theorem k3_c23_14 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP4 P2 I_c23_14 T_c23) = true := by decide +kernel
theorem bx_c23_14 {l Y x w1 w2 : ℝ} (M : MsgOk T_c23.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c23_14.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c23_14.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c23.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c23 l Y x w1 w2 :=
  int_sound ok_c23_14 w0_c23_14 w1_c23_14 w2_c23_14 w3_c23_14 k0_c23_14 k1_c23_14 k2_c23_14 k3_c23_14 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c23_15 : Iv := ⟨(3/8), (7/16), (23617/50000), (257/400), (11221/20000), (24521/25000), (82669/100000), (45039/50000), (13/32)⟩
theorem ok_c23_15 : okI P1 I_c23_15 = true := by decide +kernel
theorem w0_c23_15 : (iP1 P1 I_c23_15 T_c23).wf = true := by decide +kernel
theorem k0_c23_15 : check (.cut 2 .leaf .leaf) (iP1 P1 I_c23_15 T_c23) = true := by decide +kernel
theorem w1_c23_15 : (iP2 P1 I_c23_15 T_c23).wf = true := by decide +kernel
theorem k1_c23_15 : check .leaf (iP2 P1 I_c23_15 T_c23) = true := by decide +kernel
theorem w2_c23_15 : (iP3 P1 I_c23_15 T_c23).wf = true := by decide +kernel
theorem k2_c23_15 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P1 I_c23_15 T_c23) = true := by decide +kernel
theorem w3_c23_15 : (iP4 P1 I_c23_15 T_c23).wf = true := by decide +kernel
theorem k3_c23_15 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P1 I_c23_15 T_c23) = true := by decide +kernel
theorem bx_c23_15 {l Y x w1 w2 : ℝ} (M : MsgOk T_c23.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c23_15.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c23_15.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c23.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c23 l Y x w1 w2 :=
  int_sound ok_c23_15 w0_c23_15 w1_c23_15 w2_c23_15 w3_c23_15 k0_c23_15 k1_c23_15 k2_c23_15 k3_c23_15 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c23_16 : Iv := ⟨(7/16), (1/2), (53319/100000), (70803/100000), (15611/25000), (82669/100000), (13863/20000), (9471/12500), (15/32)⟩
theorem ok_c23_16 : okI P1 I_c23_16 = true := by decide +kernel
theorem w0_c23_16 : (iP1 P1 I_c23_16 T_c23).wf = true := by decide +kernel
theorem k0_c23_16 : check .leaf (iP1 P1 I_c23_16 T_c23) = true := by decide +kernel
theorem w1_c23_16 : (iP2 P1 I_c23_16 T_c23).wf = true := by decide +kernel
theorem k1_c23_16 : check .leaf (iP2 P1 I_c23_16 T_c23) = true := by decide +kernel
theorem w2_c23_16 : (iP3 P1 I_c23_16 T_c23).wf = true := by decide +kernel
theorem k2_c23_16 : check (.cut 2 .leaf .leaf) (iP3 P1 I_c23_16 T_c23) = true := by decide +kernel
theorem w3_c23_16 : (iP4 P1 I_c23_16 T_c23).wf = true := by decide +kernel
theorem k3_c23_16 : check (.cut 2 .leaf .leaf) (iP4 P1 I_c23_16 T_c23) = true := by decide +kernel
theorem bx_c23_16 {l Y x w1 w2 : ℝ} (M : MsgOk T_c23.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c23_16.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c23_16.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c23.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c23 l Y x w1 w2 :=
  int_sound ok_c23_16 w0_c23_16 w1_c23_16 w2_c23_16 w3_c23_16 k0_c23_16 k1_c23_16 k2_c23_16 k3_c23_16 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c23_17 : Iv := ⟨(3/8), (1/2), (28619/50000), (40657/50000), (70001/100000), (24521/25000), (13863/20000), (82667/100000), (7/16)⟩
theorem ok_c23_17 : okI P2 I_c23_17 = true := by decide +kernel
theorem w0_c23_17 : (iP1 P2 I_c23_17 T_c23).wf = true := by decide +kernel
theorem k0_c23_17 : check (.cut 2 .leaf .leaf) (iP1 P2 I_c23_17 T_c23) = true := by decide +kernel
theorem w1_c23_17 : (iP2 P2 I_c23_17 T_c23).wf = true := by decide +kernel
theorem k1_c23_17 : check (.cut 2 .leaf .leaf) (iP2 P2 I_c23_17 T_c23) = true := by decide +kernel
theorem w2_c23_17 : (iP3 P2 I_c23_17 T_c23).wf = true := by decide +kernel
theorem k2_c23_17 : check (.cut 2 .leaf .leaf) (iP3 P2 I_c23_17 T_c23) = true := by decide +kernel
theorem w3_c23_17 : (iP4 P2 I_c23_17 T_c23).wf = true := by decide +kernel
theorem k3_c23_17 : check (.cut 2 .leaf .leaf) (iP4 P2 I_c23_17 T_c23) = true := by decide +kernel
theorem bx_c23_17 {l Y x w1 w2 : ℝ} (M : MsgOk T_c23.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c23_17.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c23_17.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c23.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c23 l Y x w1 w2 :=
  int_sound ok_c23_17 w0_c23_17 w1_c23_17 w2_c23_17 w3_c23_17 k0_c23_17 k1_c23_17 k2_c23_17 k3_c23_17 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c23_18 : Iv := ⟨(1/2), (5/8), (11811/20000), (94341/100000), (9781/12500), (13863/20000), (47001/100000), (1798/3125), (9/16)⟩
theorem ok_c23_18 : okI P0 I_c23_18 = true := by decide +kernel
theorem w0_c23_18 : (iP1 P0 I_c23_18 T_c23).wf = true := by decide +kernel
theorem k0_c23_18 : check .leaf (iP1 P0 I_c23_18 T_c23) = true := by decide +kernel
theorem w1_c23_18 : (iP2 P0 I_c23_18 T_c23).wf = true := by decide +kernel
theorem k1_c23_18 : check .leaf (iP2 P0 I_c23_18 T_c23) = true := by decide +kernel
theorem w2_c23_18 : (iP3 P0 I_c23_18 T_c23).wf = true := by decide +kernel
theorem k2_c23_18 : check (.cut 2 .leaf .leaf) (iP3 P0 I_c23_18 T_c23) = true := by decide +kernel
theorem w3_c23_18 : (iP4 P0 I_c23_18 T_c23).wf = true := by decide +kernel
theorem k3_c23_18 : check (.cut 2 .leaf .leaf) (iP4 P0 I_c23_18 T_c23) = true := by decide +kernel
theorem bx_c23_18 {l Y x w1 w2 : ℝ} (M : MsgOk T_c23.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c23_18.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c23_18.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c23.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c23 l Y x w1 w2 :=
  int_sound ok_c23_18 w0_c23_18 w1_c23_18 w2_c23_18 w3_c23_18 k0_c23_18 k1_c23_18 k2_c23_18 k3_c23_18 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c23_19 : Iv := ⟨(5/8), (3/4), (34813/50000), (21173/20000), (4469/5000), (47001/100000), (28769/100000), (37469/100000), (11/16)⟩
theorem ok_c23_19 : okI P0 I_c23_19 = true := by decide +kernel
theorem w0_c23_19 : (iP1 P0 I_c23_19 T_c23).wf = true := by decide +kernel
theorem k0_c23_19 : check .leaf (iP1 P0 I_c23_19 T_c23) = true := by decide +kernel
theorem w1_c23_19 : (iP2 P0 I_c23_19 T_c23).wf = true := by decide +kernel
theorem k1_c23_19 : check .leaf (iP2 P0 I_c23_19 T_c23) = true := by decide +kernel
theorem w2_c23_19 : (iP3 P0 I_c23_19 T_c23).wf = true := by decide +kernel
theorem k2_c23_19 : check .leaf (iP3 P0 I_c23_19 T_c23) = true := by decide +kernel
theorem w3_c23_19 : (iP4 P0 I_c23_19 T_c23).wf = true := by decide +kernel
theorem k3_c23_19 : check .leaf (iP4 P0 I_c23_19 T_c23) = true := by decide +kernel
theorem bx_c23_19 {l Y x w1 w2 : ℝ} (M : MsgOk T_c23.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c23_19.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c23_19.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c23.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c23 l Y x w1 w2 :=
  int_sound ok_c23_19 w0_c23_19 w1_c23_19 w2_c23_19 w3_c23_19 k0_c23_19 k1_c23_19 k2_c23_19 k3_c23_19 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c23_20 : Iv := ⟨(3/4), (7/8), (15837/20000), (116197/100000), (19879/20000), (28769/100000), (6677/50000), (20763/100000), (13/16)⟩
theorem ok_c23_20 : okI P0 I_c23_20 = true := by decide +kernel
theorem w0_c23_20 : (iP1 P0 I_c23_20 T_c23).wf = true := by decide +kernel
theorem k0_c23_20 : check .leaf (iP1 P0 I_c23_20 T_c23) = true := by decide +kernel
theorem w1_c23_20 : (iP2 P0 I_c23_20 T_c23).wf = true := by decide +kernel
theorem k1_c23_20 : check .leaf (iP2 P0 I_c23_20 T_c23) = true := by decide +kernel
theorem w2_c23_20 : (iP3 P0 I_c23_20 T_c23).wf = true := by decide +kernel
theorem k2_c23_20 : check .leaf (iP3 P0 I_c23_20 T_c23) = true := by decide +kernel
theorem w3_c23_20 : (iP4 P0 I_c23_20 T_c23).wf = true := by decide +kernel
theorem k3_c23_20 : check .leaf (iP4 P0 I_c23_20 T_c23) = true := by decide +kernel
theorem bx_c23_20 {l Y x w1 w2 : ℝ} (M : MsgOk T_c23.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c23_20.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c23_20.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c23.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c23 l Y x w1 w2 :=
  int_sound ok_c23_20 w0_c23_20 w1_c23_20 w2_c23_20 w3_c23_20 k0_c23_20 k1_c23_20 k2_c23_20 k3_c23_20 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c23_21 : Iv := ⟨(7/8), (1), (8791/10000), (125561/100000), (108499/100000), (6677/50000), (0), (0), (1)⟩
theorem ok_c23_21 : okI P0 I_c23_21 = true := by decide +kernel
theorem w0_c23_21 : (iP1 P0 I_c23_21 T_c23).wf = true := by decide +kernel
theorem k0_c23_21 : check .leaf (iP1 P0 I_c23_21 T_c23) = true := by decide +kernel
theorem w1_c23_21 : (iP2 P0 I_c23_21 T_c23).wf = true := by decide +kernel
theorem k1_c23_21 : check .leaf (iP2 P0 I_c23_21 T_c23) = true := by decide +kernel
theorem w2_c23_21 : (iP3 P0 I_c23_21 T_c23).wf = true := by decide +kernel
theorem k2_c23_21 : check .leaf (iP3 P0 I_c23_21 T_c23) = true := by decide +kernel
theorem w3_c23_21 : (iP4 P0 I_c23_21 T_c23).wf = true := by decide +kernel
theorem k3_c23_21 : check .leaf (iP4 P0 I_c23_21 T_c23) = true := by decide +kernel
theorem bx_c23_21 {l Y x w1 w2 : ℝ} (M : MsgOk T_c23.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c23_21.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c23_21.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c23.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c23 l Y x w1 w2 :=
  int_sound ok_c23_21 w0_c23_21 w1_c23_21 w2_c23_21 w3_c23_21 k0_c23_21 k1_c23_21 k2_c23_21 k3_c23_21 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r23_0 : Iv := ⟨(0), (1/128), (0), (1941/100000), (61/6250), (0), (121301/25000), (242601/50000), (1)⟩
theorem ok_r23_0 : okT P0 I_r23_0 = true := by decide +kernel
theorem w0_r23_0 : (tP1 P0 I_r23_0 T_r23).wf = true := by decide +kernel
theorem k0_r23_0 : check .leaf (tP1 P0 I_r23_0 T_r23) = true := by decide +kernel
theorem w1_r23_0 : (tP2 P0 I_r23_0 T_r23).wf = true := by decide +kernel
theorem k1_r23_0 : check .leaf (tP2 P0 I_r23_0 T_r23) = true := by decide +kernel
theorem w2_r23_0 : (tP3 P0 I_r23_0 T_r23).wf = true := by decide +kernel
theorem k2_r23_0 : check .leaf (tP3 P0 I_r23_0 T_r23) = true := by decide +kernel
theorem w3_r23_0 : (tP4 P0 I_r23_0 T_r23).wf = true := by decide +kernel
theorem k3_r23_0 : check .leaf (tP4 P0 I_r23_0 T_r23) = true := by decide +kernel
theorem bx_r23_0 {l Y x w1 w2 : ℝ} (M : MsgOk T_r23.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he1 : Real.exp (-Y) ≤ (I_r23_0.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r23.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r23 l Y x w1 w2 :=
  tail_sound ok_r23_0 w0_r23_0 w1_r23_0 w2_r23_0 w3_r23_0 k0_r23_0 k1_r23_0 k2_r23_0 k3_r23_0 M lo hi Y0 he1 x0 x1 hr
def I_r23_1 : Iv := ⟨(1/128), (1/64), (1249/100000), (1923/50000), (1279/50000), (121301/25000), (415889/100000), (27791/6250), (3/256)⟩
theorem ok_r23_1 : okI P0 I_r23_1 = true := by decide +kernel
theorem w0_r23_1 : (iP1 P0 I_r23_1 T_r23).wf = true := by decide +kernel
theorem k0_r23_1 : check .leaf (iP1 P0 I_r23_1 T_r23) = true := by decide +kernel
theorem w1_r23_1 : (iP2 P0 I_r23_1 T_r23).wf = true := by decide +kernel
theorem k1_r23_1 : check .leaf (iP2 P0 I_r23_1 T_r23) = true := by decide +kernel
theorem w2_r23_1 : (iP3 P0 I_r23_1 T_r23).wf = true := by decide +kernel
theorem k2_r23_1 : check .leaf (iP3 P0 I_r23_1 T_r23) = true := by decide +kernel
theorem w3_r23_1 : (iP4 P0 I_r23_1 T_r23).wf = true := by decide +kernel
theorem k3_r23_1 : check .leaf (iP4 P0 I_r23_1 T_r23) = true := by decide +kernel
theorem bx_r23_1 {l Y x w1 w2 : ℝ} (M : MsgOk T_r23.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r23_1.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r23_1.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r23.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r23 l Y x w1 w2 :=
  int_sound ok_r23_1 w0_r23_1 w1_r23_1 w2_r23_1 w3_r23_1 k0_r23_1 k1_r23_1 k2_r23_1 k3_r23_1 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r23_2 : Iv := ⟨(1/64), (1/32), (621/25000), (7551/100000), (5051/100000), (415889/100000), (173287/50000), (375341/100000), (3/128)⟩
theorem ok_r23_2 : okI P0 I_r23_2 = true := by decide +kernel
theorem w0_r23_2 : (iP1 P0 I_r23_2 T_r23).wf = true := by decide +kernel
theorem k0_r23_2 : check .leaf (iP1 P0 I_r23_2 T_r23) = true := by decide +kernel
theorem w1_r23_2 : (iP2 P0 I_r23_2 T_r23).wf = true := by decide +kernel
theorem k1_r23_2 : check .leaf (iP2 P0 I_r23_2 T_r23) = true := by decide +kernel
theorem w2_r23_2 : (iP3 P0 I_r23_2 T_r23).wf = true := by decide +kernel
theorem k2_r23_2 : check .leaf (iP3 P0 I_r23_2 T_r23) = true := by decide +kernel
theorem w3_r23_2 : (iP4 P0 I_r23_2 T_r23).wf = true := by decide +kernel
theorem k3_r23_2 : check .leaf (iP4 P0 I_r23_2 T_r23) = true := by decide +kernel
theorem bx_r23_2 {l Y x w1 w2 : ℝ} (M : MsgOk T_r23.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r23_2.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r23_2.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r23.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r23 l Y x w1 w2 :=
  int_sound ok_r23_2 w0_r23_2 w1_r23_2 w2_r23_2 w3_r23_2 k0_r23_2 k1_r23_2 k2_r23_2 k3_r23_2 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r23_3 : Iv := ⟨(1/32), (1/16), (1227/25000), (3643/25000), (4929/50000), (173287/50000), (13863/5000), (153013/50000), (3/64)⟩
theorem ok_r23_3 : okI P0 I_r23_3 = true := by decide +kernel
theorem w0_r23_3 : (iP1 P0 I_r23_3 T_r23).wf = true := by decide +kernel
theorem k0_r23_3 : check .leaf (iP1 P0 I_r23_3 T_r23) = true := by decide +kernel
theorem w1_r23_3 : (iP2 P0 I_r23_3 T_r23).wf = true := by decide +kernel
theorem k1_r23_3 : check .leaf (iP2 P0 I_r23_3 T_r23) = true := by decide +kernel
theorem w2_r23_3 : (iP3 P0 I_r23_3 T_r23).wf = true := by decide +kernel
theorem k2_r23_3 : check .leaf (iP3 P0 I_r23_3 T_r23) = true := by decide +kernel
theorem w3_r23_3 : (iP4 P0 I_r23_3 T_r23).wf = true := by decide +kernel
theorem k3_r23_3 : check .leaf (iP4 P0 I_r23_3 T_r23) = true := by decide +kernel
theorem bx_r23_3 {l Y x w1 w2 : ℝ} (M : MsgOk T_r23.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r23_3.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r23_3.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r23.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r23 l Y x w1 w2 :=
  int_sound ok_r23_3 w0_r23_3 w1_r23_3 w2_r23_3 w3_r23_3 k0_r23_3 k1_r23_3 k2_r23_3 k3_r23_3 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r23_4 : Iv := ⟨(1/16), (1/8), (9587/100000), (3411/12500), (1883/10000), (13863/5000), (41589/20000), (29589/12500), (3/32)⟩
theorem ok_r23_4 : okI P0 I_r23_4 = true := by decide +kernel
theorem w0_r23_4 : (iP1 P0 I_r23_4 T_r23).wf = true := by decide +kernel
theorem k0_r23_4 : check .leaf (iP1 P0 I_r23_4 T_r23) = true := by decide +kernel
theorem w1_r23_4 : (iP2 P0 I_r23_4 T_r23).wf = true := by decide +kernel
theorem k1_r23_4 : check .leaf (iP2 P0 I_r23_4 T_r23) = true := by decide +kernel
theorem w2_r23_4 : (iP3 P0 I_r23_4 T_r23).wf = true := by decide +kernel
theorem k2_r23_4 : check .leaf (iP3 P0 I_r23_4 T_r23) = true := by decide +kernel
theorem w3_r23_4 : (iP4 P0 I_r23_4 T_r23).wf = true := by decide +kernel
theorem k3_r23_4 : check .leaf (iP4 P0 I_r23_4 T_r23) = true := by decide +kernel
theorem bx_r23_4 {l Y x w1 w2 : ℝ} (M : MsgOk T_r23.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r23_4.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r23_4.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r23.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r23 l Y x w1 w2 :=
  int_sound ok_r23_4 w0_r23_4 w1_r23_4 w2_r23_4 w3_r23_4 k0_r23_4 k1_r23_4 k2_r23_4 k3_r23_4 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r23_5 : Iv := ⟨(1/8), (3/16), (573/3125), (4821/12500), (7241/25000), (41589/20000), (83699/50000), (185629/100000), (5/32)⟩
theorem ok_r23_5 : okI P0 I_r23_5 = true := by decide +kernel
theorem w0_r23_5 : (iP1 P0 I_r23_5 T_r23).wf = true := by decide +kernel
theorem k0_r23_5 : check .leaf (iP1 P0 I_r23_5 T_r23) = true := by decide +kernel
theorem w1_r23_5 : (iP2 P0 I_r23_5 T_r23).wf = true := by decide +kernel
theorem k1_r23_5 : check .leaf (iP2 P0 I_r23_5 T_r23) = true := by decide +kernel
theorem w2_r23_5 : (iP3 P0 I_r23_5 T_r23).wf = true := by decide +kernel
theorem k2_r23_5 : check .leaf (iP3 P0 I_r23_5 T_r23) = true := by decide +kernel
theorem w3_r23_5 : (iP4 P0 I_r23_5 T_r23).wf = true := by decide +kernel
theorem k3_r23_5 : check .leaf (iP4 P0 I_r23_5 T_r23) = true := by decide +kernel
theorem bx_r23_5 {l Y x w1 w2 : ℝ} (M : MsgOk T_r23.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r23_5.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r23_5.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r23.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r23 l Y x w1 w2 :=
  int_sound ok_r23_5 w0_r23_5 w1_r23_5 w2_r23_5 w3_r23_5 k0_r23_5 k1_r23_5 k2_r23_5 k3_r23_5 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r23_6 : Iv := ⟨(3/16), (1/4), (1319/5000), (1522/3125), (7633/20000), (83699/50000), (13863/10000), (75991/50000), (7/32)⟩
theorem ok_r23_6 : okI P0 I_r23_6 = true := by decide +kernel
theorem w0_r23_6 : (iP1 P0 I_r23_6 T_r23).wf = true := by decide +kernel
theorem k0_r23_6 : check .leaf (iP1 P0 I_r23_6 T_r23) = true := by decide +kernel
theorem w1_r23_6 : (iP2 P0 I_r23_6 T_r23).wf = true := by decide +kernel
theorem k1_r23_6 : check .leaf (iP2 P0 I_r23_6 T_r23) = true := by decide +kernel
theorem w2_r23_6 : (iP3 P0 I_r23_6 T_r23).wf = true := by decide +kernel
theorem k2_r23_6 : check .leaf (iP3 P0 I_r23_6 T_r23) = true := by decide +kernel
theorem w3_r23_6 : (iP4 P0 I_r23_6 T_r23).wf = true := by decide +kernel
theorem k3_r23_6 : check .leaf (iP4 P0 I_r23_6 T_r23) = true := by decide +kernel
theorem bx_r23_6 {l Y x w1 w2 : ℝ} (M : MsgOk T_r23.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r23_6.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r23_6.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r23.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r23 l Y x w1 w2 :=
  int_sound ok_r23_6 w0_r23_6 w1_r23_6 w2_r23_6 w3_r23_6 k0_r23_6 k1_r23_6 k2_r23_6 k3_r23_6 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r23_7 : Iv := ⟨(1/4), (3/8), (1353/4000), (66333/100000), (10279/20000), (13863/10000), (24521/25000), (58157/50000), (5/16)⟩
theorem ok_r23_7 : okI P0 I_r23_7 = true := by decide +kernel
theorem w0_r23_7 : (iP1 P0 I_r23_7 T_r23).wf = true := by decide +kernel
theorem k0_r23_7 : check .leaf (iP1 P0 I_r23_7 T_r23) = true := by decide +kernel
theorem w1_r23_7 : (iP2 P0 I_r23_7 T_r23).wf = true := by decide +kernel
theorem k1_r23_7 : check .leaf (iP2 P0 I_r23_7 T_r23) = true := by decide +kernel
theorem w2_r23_7 : (iP3 P0 I_r23_7 T_r23).wf = true := by decide +kernel
theorem k2_r23_7 : check .leaf (iP3 P0 I_r23_7 T_r23) = true := by decide +kernel
theorem w3_r23_7 : (iP4 P0 I_r23_7 T_r23).wf = true := by decide +kernel
theorem k3_r23_7 : check .leaf (iP4 P0 I_r23_7 T_r23) = true := by decide +kernel
theorem bx_r23_7 {l Y x w1 w2 : ℝ} (M : MsgOk T_r23.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r23_7.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r23_7.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r23.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r23 l Y x w1 w2 :=
  int_sound ok_r23_7 w0_r23_7 w1_r23_7 w2_r23_7 w3_r23_7 k0_r23_7 k1_r23_7 k2_r23_7 k3_r23_7 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r23_8 : Iv := ⟨(3/8), (1/2), (23617/50000), (40657/50000), (1643/2500), (24521/25000), (13863/20000), (82667/100000), (7/16)⟩
theorem ok_r23_8 : okI P0 I_r23_8 = true := by decide +kernel
theorem w0_r23_8 : (iP1 P0 I_r23_8 T_r23).wf = true := by decide +kernel
theorem k0_r23_8 : check .leaf (iP1 P0 I_r23_8 T_r23) = true := by decide +kernel
theorem w1_r23_8 : (iP2 P0 I_r23_8 T_r23).wf = true := by decide +kernel
theorem k1_r23_8 : check .leaf (iP2 P0 I_r23_8 T_r23) = true := by decide +kernel
theorem w2_r23_8 : (iP3 P0 I_r23_8 T_r23).wf = true := by decide +kernel
theorem k2_r23_8 : check .leaf (iP3 P0 I_r23_8 T_r23) = true := by decide +kernel
theorem w3_r23_8 : (iP4 P0 I_r23_8 T_r23).wf = true := by decide +kernel
theorem k3_r23_8 : check .leaf (iP4 P0 I_r23_8 T_r23) = true := by decide +kernel
theorem bx_r23_8 {l Y x w1 w2 : ℝ} (M : MsgOk T_r23.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r23_8.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r23_8.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r23.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r23 l Y x w1 w2 :=
  int_sound ok_r23_8 w0_r23_8 w1_r23_8 w2_r23_8 w3_r23_8 k0_r23_8 k1_r23_8 k2_r23_8 k3_r23_8 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r23_9 : Iv := ⟨(1/2), (5/8), (11811/20000), (94341/100000), (9781/12500), (13863/20000), (47001/100000), (1798/3125), (9/16)⟩
theorem ok_r23_9 : okI P0 I_r23_9 = true := by decide +kernel
theorem w0_r23_9 : (iP1 P0 I_r23_9 T_r23).wf = true := by decide +kernel
theorem k0_r23_9 : check .leaf (iP1 P0 I_r23_9 T_r23) = true := by decide +kernel
theorem w1_r23_9 : (iP2 P0 I_r23_9 T_r23).wf = true := by decide +kernel
theorem k1_r23_9 : check .leaf (iP2 P0 I_r23_9 T_r23) = true := by decide +kernel
theorem w2_r23_9 : (iP3 P0 I_r23_9 T_r23).wf = true := by decide +kernel
theorem k2_r23_9 : check .leaf (iP3 P0 I_r23_9 T_r23) = true := by decide +kernel
theorem w3_r23_9 : (iP4 P0 I_r23_9 T_r23).wf = true := by decide +kernel
theorem k3_r23_9 : check .leaf (iP4 P0 I_r23_9 T_r23) = true := by decide +kernel
theorem bx_r23_9 {l Y x w1 w2 : ℝ} (M : MsgOk T_r23.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r23_9.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r23_9.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r23.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r23 l Y x w1 w2 :=
  int_sound ok_r23_9 w0_r23_9 w1_r23_9 w2_r23_9 w3_r23_9 k0_r23_9 k1_r23_9 k2_r23_9 k3_r23_9 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r23_10 : Iv := ⟨(5/8), (3/4), (34813/50000), (21173/20000), (4469/5000), (47001/100000), (28769/100000), (37469/100000), (11/16)⟩
theorem ok_r23_10 : okI P0 I_r23_10 = true := by decide +kernel
theorem w0_r23_10 : (iP1 P0 I_r23_10 T_r23).wf = true := by decide +kernel
theorem k0_r23_10 : check .leaf (iP1 P0 I_r23_10 T_r23) = true := by decide +kernel
theorem w1_r23_10 : (iP2 P0 I_r23_10 T_r23).wf = true := by decide +kernel
theorem k1_r23_10 : check .leaf (iP2 P0 I_r23_10 T_r23) = true := by decide +kernel
theorem w2_r23_10 : (iP3 P0 I_r23_10 T_r23).wf = true := by decide +kernel
theorem k2_r23_10 : check .leaf (iP3 P0 I_r23_10 T_r23) = true := by decide +kernel
theorem w3_r23_10 : (iP4 P0 I_r23_10 T_r23).wf = true := by decide +kernel
theorem k3_r23_10 : check .leaf (iP4 P0 I_r23_10 T_r23) = true := by decide +kernel
theorem bx_r23_10 {l Y x w1 w2 : ℝ} (M : MsgOk T_r23.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r23_10.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r23_10.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r23.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r23 l Y x w1 w2 :=
  int_sound ok_r23_10 w0_r23_10 w1_r23_10 w2_r23_10 w3_r23_10 k0_r23_10 k1_r23_10 k2_r23_10 k3_r23_10 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r23_11 : Iv := ⟨(3/4), (7/8), (15837/20000), (116197/100000), (19879/20000), (28769/100000), (6677/50000), (20763/100000), (13/16)⟩
theorem ok_r23_11 : okI P0 I_r23_11 = true := by decide +kernel
theorem w0_r23_11 : (iP1 P0 I_r23_11 T_r23).wf = true := by decide +kernel
theorem k0_r23_11 : check .leaf (iP1 P0 I_r23_11 T_r23) = true := by decide +kernel
theorem w1_r23_11 : (iP2 P0 I_r23_11 T_r23).wf = true := by decide +kernel
theorem k1_r23_11 : check .leaf (iP2 P0 I_r23_11 T_r23) = true := by decide +kernel
theorem w2_r23_11 : (iP3 P0 I_r23_11 T_r23).wf = true := by decide +kernel
theorem k2_r23_11 : check .leaf (iP3 P0 I_r23_11 T_r23) = true := by decide +kernel
theorem w3_r23_11 : (iP4 P0 I_r23_11 T_r23).wf = true := by decide +kernel
theorem k3_r23_11 : check .leaf (iP4 P0 I_r23_11 T_r23) = true := by decide +kernel
theorem bx_r23_11 {l Y x w1 w2 : ℝ} (M : MsgOk T_r23.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r23_11.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r23_11.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r23.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r23 l Y x w1 w2 :=
  int_sound ok_r23_11 w0_r23_11 w1_r23_11 w2_r23_11 w3_r23_11 k0_r23_11 k1_r23_11 k2_r23_11 k3_r23_11 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_r23_12 : Iv := ⟨(7/8), (1), (8791/10000), (125561/100000), (108499/100000), (6677/50000), (0), (0), (1)⟩
theorem ok_r23_12 : okI P0 I_r23_12 = true := by decide +kernel
theorem w0_r23_12 : (iP1 P0 I_r23_12 T_r23).wf = true := by decide +kernel
theorem k0_r23_12 : check .leaf (iP1 P0 I_r23_12 T_r23) = true := by decide +kernel
theorem w1_r23_12 : (iP2 P0 I_r23_12 T_r23).wf = true := by decide +kernel
theorem k1_r23_12 : check .leaf (iP2 P0 I_r23_12 T_r23) = true := by decide +kernel
theorem w2_r23_12 : (iP3 P0 I_r23_12 T_r23).wf = true := by decide +kernel
theorem k2_r23_12 : check .leaf (iP3 P0 I_r23_12 T_r23) = true := by decide +kernel
theorem w3_r23_12 : (iP4 P0 I_r23_12 T_r23).wf = true := by decide +kernel
theorem k3_r23_12 : check .leaf (iP4 P0 I_r23_12 T_r23) = true := by decide +kernel
theorem bx_r23_12 {l Y x w1 w2 : ℝ} (M : MsgOk T_r23.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_r23_12.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_r23_12.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_r23.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_r23 l Y x w1 w2 :=
  int_sound ok_r23_12 w0_r23_12 w1_r23_12 w2_r23_12 w3_r23_12 k0_r23_12 k1_r23_12 k2_r23_12 k3_r23_12 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a33_0 : Iv := ⟨(0), (1/128), (0), (1941/100000), (61/6250), (0), (121301/25000), (242601/50000), (1)⟩
theorem ok_a33_0 : okT P0 I_a33_0 = true := by decide +kernel
theorem w0_a33_0 : (tP1 P0 I_a33_0 T_a33).wf = true := by decide +kernel
theorem k0_a33_0 : check (.cut 2 .leaf .leaf) (tP1 P0 I_a33_0 T_a33) = true := by decide +kernel
theorem w1_a33_0 : (tP2 P0 I_a33_0 T_a33).wf = true := by decide +kernel
theorem k1_a33_0 : check .leaf (tP2 P0 I_a33_0 T_a33) = true := by decide +kernel
theorem w2_a33_0 : (tP3 P0 I_a33_0 T_a33).wf = true := by decide +kernel
theorem k2_a33_0 : check .leaf (tP3 P0 I_a33_0 T_a33) = true := by decide +kernel
theorem w3_a33_0 : (tP4 P0 I_a33_0 T_a33).wf = true := by decide +kernel
theorem k3_a33_0 : check .leaf (tP4 P0 I_a33_0 T_a33) = true := by decide +kernel
theorem bx_a33_0 {l Y x w1 w2 : ℝ} (M : MsgOk T_a33.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he1 : Real.exp (-Y) ≤ (I_a33_0.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a33.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a33 l Y x w1 w2 :=
  tail_sound ok_a33_0 w0_a33_0 w1_a33_0 w2_a33_0 w3_a33_0 k0_a33_0 k1_a33_0 k2_a33_0 k3_a33_0 M lo hi Y0 he1 x0 x1 hr
def I_a33_1 : Iv := ⟨(1/128), (1/64), (1249/100000), (1923/50000), (1279/50000), (121301/25000), (415889/100000), (27791/6250), (3/256)⟩
theorem ok_a33_1 : okI P0 I_a33_1 = true := by decide +kernel
theorem w0_a33_1 : (iP1 P0 I_a33_1 T_a33).wf = true := by decide +kernel
theorem k0_a33_1 : check .leaf (iP1 P0 I_a33_1 T_a33) = true := by decide +kernel
theorem w1_a33_1 : (iP2 P0 I_a33_1 T_a33).wf = true := by decide +kernel
theorem k1_a33_1 : check .leaf (iP2 P0 I_a33_1 T_a33) = true := by decide +kernel
theorem w2_a33_1 : (iP3 P0 I_a33_1 T_a33).wf = true := by decide +kernel
theorem k2_a33_1 : check .leaf (iP3 P0 I_a33_1 T_a33) = true := by decide +kernel
theorem w3_a33_1 : (iP4 P0 I_a33_1 T_a33).wf = true := by decide +kernel
theorem k3_a33_1 : check .leaf (iP4 P0 I_a33_1 T_a33) = true := by decide +kernel
theorem bx_a33_1 {l Y x w1 w2 : ℝ} (M : MsgOk T_a33.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a33_1.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a33_1.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a33.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a33 l Y x w1 w2 :=
  int_sound ok_a33_1 w0_a33_1 w1_a33_1 w2_a33_1 w3_a33_1 k0_a33_1 k1_a33_1 k2_a33_1 k3_a33_1 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a33_2 : Iv := ⟨(1/64), (1/32), (621/25000), (7551/100000), (5051/100000), (415889/100000), (173287/50000), (375341/100000), (3/128)⟩
theorem ok_a33_2 : okI P0 I_a33_2 = true := by decide +kernel
theorem w0_a33_2 : (iP1 P0 I_a33_2 T_a33).wf = true := by decide +kernel
theorem k0_a33_2 : check (.cut 2 .leaf .leaf) (iP1 P0 I_a33_2 T_a33) = true := by decide +kernel
theorem w1_a33_2 : (iP2 P0 I_a33_2 T_a33).wf = true := by decide +kernel
theorem k1_a33_2 : check (.cut 2 .leaf .leaf) (iP2 P0 I_a33_2 T_a33) = true := by decide +kernel
theorem w2_a33_2 : (iP3 P0 I_a33_2 T_a33).wf = true := by decide +kernel
theorem k2_a33_2 : check .leaf (iP3 P0 I_a33_2 T_a33) = true := by decide +kernel
theorem w3_a33_2 : (iP4 P0 I_a33_2 T_a33).wf = true := by decide +kernel
theorem k3_a33_2 : check .leaf (iP4 P0 I_a33_2 T_a33) = true := by decide +kernel
theorem bx_a33_2 {l Y x w1 w2 : ℝ} (M : MsgOk T_a33.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a33_2.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a33_2.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a33.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a33 l Y x w1 w2 :=
  int_sound ok_a33_2 w0_a33_2 w1_a33_2 w2_a33_2 w3_a33_2 k0_a33_2 k1_a33_2 k2_a33_2 k3_a33_2 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a33_3 : Iv := ⟨(1/32), (1/16), (1227/25000), (3643/25000), (4929/50000), (173287/50000), (13863/5000), (153013/50000), (3/64)⟩
theorem ok_a33_3 : okI P0 I_a33_3 = true := by decide +kernel
theorem w0_a33_3 : (iP1 P0 I_a33_3 T_a33).wf = true := by decide +kernel
theorem k0_a33_3 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_a33_3 T_a33) = true := by decide +kernel
theorem w1_a33_3 : (iP2 P0 I_a33_3 T_a33).wf = true := by decide +kernel
theorem k1_a33_3 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P0 I_a33_3 T_a33) = true := by decide +kernel
theorem w2_a33_3 : (iP3 P0 I_a33_3 T_a33).wf = true := by decide +kernel
theorem k2_a33_3 : check (.cut 2 .leaf .leaf) (iP3 P0 I_a33_3 T_a33) = true := by decide +kernel
theorem w3_a33_3 : (iP4 P0 I_a33_3 T_a33).wf = true := by decide +kernel
theorem k3_a33_3 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P0 I_a33_3 T_a33) = true := by decide +kernel
theorem bx_a33_3 {l Y x w1 w2 : ℝ} (M : MsgOk T_a33.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a33_3.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a33_3.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a33.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a33 l Y x w1 w2 :=
  int_sound ok_a33_3 w0_a33_3 w1_a33_3 w2_a33_3 w3_a33_3 k0_a33_3 k1_a33_3 k2_a33_3 k3_a33_3 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a33_4 : Iv := ⟨(1/16), (5/64), (9587/100000), (3581/20000), (6917/50000), (13863/5000), (50989/20000), (6637/2500), (9/128)⟩
theorem ok_a33_4 : okI P0 I_a33_4 = true := by decide +kernel
theorem w0_a33_4 : (iP1 P0 I_a33_4 T_a33).wf = true := by decide +kernel
theorem k0_a33_4 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_a33_4 T_a33) = true := by decide +kernel
theorem w1_a33_4 : (iP2 P0 I_a33_4 T_a33).wf = true := by decide +kernel
theorem k1_a33_4 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P0 I_a33_4 T_a33) = true := by decide +kernel
theorem w2_a33_4 : (iP3 P0 I_a33_4 T_a33).wf = true := by decide +kernel
theorem k2_a33_4 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P0 I_a33_4 T_a33) = true := by decide +kernel
theorem w3_a33_4 : (iP4 P0 I_a33_4 T_a33).wf = true := by decide +kernel
theorem k3_a33_4 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P0 I_a33_4 T_a33) = true := by decide +kernel
theorem bx_a33_4 {l Y x w1 w2 : ℝ} (M : MsgOk T_a33.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a33_4.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a33_4.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a33.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a33 l Y x w1 w2 :=
  int_sound ok_a33_4 w0_a33_4 w1_a33_4 w2_a33_4 w3_a33_4 k0_a33_4 k1_a33_4 k2_a33_4 k3_a33_4 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a33_5 : Iv := ⟨(5/64), (11/128), (11847/100000), (4883/25000), (3941/25000), (50989/20000), (122707/50000), (50013/20000), (21/256)⟩
theorem ok_a33_5 : okI P0 I_a33_5 = true := by decide +kernel
theorem w0_a33_5 : (iP1 P0 I_a33_5 T_a33).wf = true := by decide +kernel
theorem k0_a33_5 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_a33_5 T_a33) = true := by decide +kernel
theorem w1_a33_5 : (iP2 P0 I_a33_5 T_a33).wf = true := by decide +kernel
theorem k1_a33_5 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P0 I_a33_5 T_a33) = true := by decide +kernel
theorem w2_a33_5 : (iP3 P0 I_a33_5 T_a33).wf = true := by decide +kernel
theorem k2_a33_5 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P0 I_a33_5 T_a33) = true := by decide +kernel
theorem w3_a33_5 : (iP4 P0 I_a33_5 T_a33).wf = true := by decide +kernel
theorem k3_a33_5 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP4 P0 I_a33_5 T_a33) = true := by decide +kernel
theorem bx_a33_5 {l Y x w1 w2 : ℝ} (M : MsgOk T_a33.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a33_5.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a33_5.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a33.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a33 l Y x w1 w2 :=
  int_sound ok_a33_5 w0_a33_5 w1_a33_5 w2_a33_5 w3_a33_5 k0_a33_5 k1_a33_5 k2_a33_5 k3_a33_5 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a33_6 : Iv := ⟨(11/128), (3/32), (6479/50000), (5283/25000), (1713/10000), (122707/50000), (236713/100000), (30121/12500), (23/256)⟩
theorem ok_a33_6 : okI P0 I_a33_6 = true := by decide +kernel
theorem w0_a33_6 : (iP1 P0 I_a33_6 T_a33).wf = true := by decide +kernel
theorem k0_a33_6 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_a33_6 T_a33) = true := by decide +kernel
theorem w1_a33_6 : (iP2 P0 I_a33_6 T_a33).wf = true := by decide +kernel
theorem k1_a33_6 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP2 P0 I_a33_6 T_a33) = true := by decide +kernel
theorem w2_a33_6 : (iP3 P0 I_a33_6 T_a33).wf = true := by decide +kernel
theorem k2_a33_6 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P0 I_a33_6 T_a33) = true := by decide +kernel
theorem w3_a33_6 : (iP4 P0 I_a33_6 T_a33).wf = true := by decide +kernel
theorem k3_a33_6 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP4 P0 I_a33_6 T_a33) = true := by decide +kernel
theorem bx_a33_6 {l Y x w1 w2 : ℝ} (M : MsgOk T_a33.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a33_6.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a33_6.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a33.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a33 l Y x w1 w2 :=
  int_sound ok_a33_6 w0_a33_6 w1_a33_6 w2_a33_6 w3_a33_6 k0_a33_6 k1_a33_6 k2_a33_6 k3_a33_6 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a33_7 : Iv := ⟨(3/32), (7/64), (14057/100000), (20319/100000), (8619/50000), (236713/100000), (110649/50000), (228707/100000), (13/128)⟩
theorem ok_a33_7 : okI P1 I_a33_7 = true := by decide +kernel
theorem w0_a33_7 : (iP1 P1 I_a33_7 T_a33).wf = true := by decide +kernel
theorem k0_a33_7 : check (.cut 2 .leaf .leaf) (iP1 P1 I_a33_7 T_a33) = true := by decide +kernel
theorem w1_a33_7 : (iP2 P1 I_a33_7 T_a33).wf = true := by decide +kernel
theorem k1_a33_7 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P1 I_a33_7 T_a33) = true := by decide +kernel
theorem w2_a33_7 : (iP3 P1 I_a33_7 T_a33).wf = true := by decide +kernel
theorem k2_a33_7 : check (.cut 2 .leaf .leaf) (iP3 P1 I_a33_7 T_a33) = true := by decide +kernel
theorem w3_a33_7 : (iP4 P1 I_a33_7 T_a33).wf = true := by decide +kernel
theorem k3_a33_7 : check (.cut 2 .leaf .leaf) (iP4 P1 I_a33_7 T_a33) = true := by decide +kernel
theorem bx_a33_7 {l Y x w1 w2 : ℝ} (M : MsgOk T_a33.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a33_7.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a33_7.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a33.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a33 l Y x w1 w2 :=
  int_sound ok_a33_7 w0_a33_7 w1_a33_7 w2_a33_7 w3_a33_7 k0_a33_7 k1_a33_7 k2_a33_7 k3_a33_7 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a33_8 : Iv := ⟨(3/32), (13/128), (17657/100000), (22707/100000), (4043/20000), (236713/100000), (228709/100000), (232629/100000), (25/256)⟩
theorem ok_a33_8 : okI P2 I_a33_8 = true := by decide +kernel
theorem w0_a33_8 : (iP1 P2 I_a33_8 T_a33).wf = true := by decide +kernel
theorem k0_a33_8 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_a33_8 T_a33) = true := by decide +kernel
theorem w1_a33_8 : (iP2 P2 I_a33_8 T_a33).wf = true := by decide +kernel
theorem k1_a33_8 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP2 P2 I_a33_8 T_a33) = true := by decide +kernel
theorem w2_a33_8 : (iP3 P2 I_a33_8 T_a33).wf = true := by decide +kernel
theorem k2_a33_8 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P2 I_a33_8 T_a33) = true := by decide +kernel
theorem w3_a33_8 : (iP4 P2 I_a33_8 T_a33).wf = true := by decide +kernel
theorem k3_a33_8 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP4 P2 I_a33_8 T_a33) = true := by decide +kernel
theorem bx_a33_8 {l Y x w1 w2 : ℝ} (M : MsgOk T_a33.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a33_8.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a33_8.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a33.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a33 l Y x w1 w2 :=
  int_sound ok_a33_8 w0_a33_8 w1_a33_8 w2_a33_8 w3_a33_8 k0_a33_8 k1_a33_8 k2_a33_8 k3_a33_8 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a33_9 : Iv := ⟨(13/128), (7/64), (18997/100000), (24257/100000), (21663/100000), (228709/100000), (110649/50000), (224933/100000), (27/256)⟩
theorem ok_a33_9 : okI P2 I_a33_9 = true := by decide +kernel
theorem w0_a33_9 : (iP1 P2 I_a33_9 T_a33).wf = true := by decide +kernel
theorem k0_a33_9 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_a33_9 T_a33) = true := by decide +kernel
theorem w1_a33_9 : (iP2 P2 I_a33_9 T_a33).wf = true := by decide +kernel
theorem k1_a33_9 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP2 P2 I_a33_9 T_a33) = true := by decide +kernel
theorem w2_a33_9 : (iP3 P2 I_a33_9 T_a33).wf = true := by decide +kernel
theorem k2_a33_9 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P2 I_a33_9 T_a33) = true := by decide +kernel
theorem w3_a33_9 : (iP4 P2 I_a33_9 T_a33).wf = true := by decide +kernel
theorem k3_a33_9 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP4 P2 I_a33_9 T_a33) = true := by decide +kernel
theorem bx_a33_9 {l Y x w1 w2 : ℝ} (M : MsgOk T_a33.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a33_9.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a33_9.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a33.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a33 l Y x w1 w2 :=
  int_sound ok_a33_9 w0_a33_9 w1_a33_9 w2_a33_9 w3_a33_9 k0_a33_9 k1_a33_9 k2_a33_9 k3_a33_9 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a33_10 : Iv := ⟨(7/64), (1/8), (16219/100000), (716/3125), (19623/100000), (110649/50000), (41589/20000), (214397/100000), (15/128)⟩
theorem ok_a33_10 : okI P1 I_a33_10 = true := by decide +kernel
theorem w0_a33_10 : (iP1 P1 I_a33_10 T_a33).wf = true := by decide +kernel
theorem k0_a33_10 : check (.cut 2 .leaf .leaf) (iP1 P1 I_a33_10 T_a33) = true := by decide +kernel
theorem w1_a33_10 : (iP2 P1 I_a33_10 T_a33).wf = true := by decide +kernel
theorem k1_a33_10 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P1 I_a33_10 T_a33) = true := by decide +kernel
theorem w2_a33_10 : (iP3 P1 I_a33_10 T_a33).wf = true := by decide +kernel
theorem k2_a33_10 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P1 I_a33_10 T_a33) = true := by decide +kernel
theorem w3_a33_10 : (iP4 P1 I_a33_10 T_a33).wf = true := by decide +kernel
theorem k3_a33_10 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P1 I_a33_10 T_a33) = true := by decide +kernel
theorem bx_a33_10 {l Y x w1 w2 : ℝ} (M : MsgOk T_a33.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a33_10.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a33_10.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a33.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a33 l Y x w1 w2 :=
  int_sound ok_a33_10 w0_a33_10 w1_a33_10 w2_a33_10 w3_a33_10 k0_a33_10 k1_a33_10 k2_a33_10 k3_a33_10 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a33_11 : Iv := ⟨(7/64), (15/128), (20319/100000), (3223/12500), (2309/10000), (110649/50000), (214399/100000), (217787/100000), (29/256)⟩
theorem ok_a33_11 : okI P2 I_a33_11 = true := by decide +kernel
theorem w0_a33_11 : (iP1 P2 I_a33_11 T_a33).wf = true := by decide +kernel
theorem k0_a33_11 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_a33_11 T_a33) = true := by decide +kernel
theorem w1_a33_11 : (iP2 P2 I_a33_11 T_a33).wf = true := by decide +kernel
theorem k1_a33_11 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP2 P2 I_a33_11 T_a33) = true := by decide +kernel
theorem w2_a33_11 : (iP3 P2 I_a33_11 T_a33).wf = true := by decide +kernel
theorem k2_a33_11 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P2 I_a33_11 T_a33) = true := by decide +kernel
theorem w3_a33_11 : (iP4 P2 I_a33_11 T_a33).wf = true := by decide +kernel
theorem k3_a33_11 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP4 P2 I_a33_11 T_a33) = true := by decide +kernel
theorem bx_a33_11 {l Y x w1 w2 : ℝ} (M : MsgOk T_a33.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a33_11.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a33_11.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a33.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a33 l Y x w1 w2 :=
  int_sound ok_a33_11 w0_a33_11 w1_a33_11 w2_a33_11 w3_a33_11 k0_a33_11 k1_a33_11 k2_a33_11 k3_a33_11 M lo hi Y0 he0 he1 x0 x1 hr hw
end FPL.Disp.Mixed.Window
