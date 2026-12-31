import FPL.Disp.Mixed.Data

/-!
# 5.6(b) (computation) on [1.61, 2.51], part 018

Kernel checks of cells of the certificate of `FPL/Disp/Mixed/Window.lean`: on each cell four polynomials are positive.

S is claimed, not established.
-/

namespace FPL.Disp.Mixed.Window
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
def I_a30_47 : Iv := ⟨(3/4), (25/32), (90041/100000), (9591/10000), (4651/5000), (28769/100000), (24687/100000), (13353/50000), (49/64)⟩
theorem ok_a30_47 : okI P8 I_a30_47 = true := by decide +kernel
theorem w0_a30_47 : (iP1 P8 I_a30_47 T_a30).wf = true := by decide +kernel
theorem k0_a30_47 : check .leaf (iP1 P8 I_a30_47 T_a30) = true := by decide +kernel
theorem w1_a30_47 : (iP2 P8 I_a30_47 T_a30).wf = true := by decide +kernel
theorem k1_a30_47 : check .leaf (iP2 P8 I_a30_47 T_a30) = true := by decide +kernel
theorem w2_a30_47 : (iP3 P8 I_a30_47 T_a30).wf = true := by decide +kernel
theorem k2_a30_47 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P8 I_a30_47 T_a30) = true := by decide +kernel
theorem w3_a30_47 : (iP4 P8 I_a30_47 T_a30).wf = true := by decide +kernel
theorem k3_a30_47 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P8 I_a30_47 T_a30) = true := by decide +kernel
theorem bx_a30_47 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_47.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_47.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_47 w0_a30_47 w1_a30_47 w2_a30_47 w3_a30_47 k0_a30_47 k1_a30_47 k2_a30_47 k3_a30_47 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_48 : Iv := ⟨(25/32), (13/16), (23121/25000), (98347/100000), (4773/5000), (24687/100000), (4153/20000), (4541/20000), (51/64)⟩
theorem ok_a30_48 : okI P8 I_a30_48 = true := by decide +kernel
theorem w0_a30_48 : (iP1 P8 I_a30_48 T_a30).wf = true := by decide +kernel
theorem k0_a30_48 : check .leaf (iP1 P8 I_a30_48 T_a30) = true := by decide +kernel
theorem w1_a30_48 : (iP2 P8 I_a30_48 T_a30).wf = true := by decide +kernel
theorem k1_a30_48 : check .leaf (iP2 P8 I_a30_48 T_a30) = true := by decide +kernel
theorem w2_a30_48 : (iP3 P8 I_a30_48 T_a30).wf = true := by decide +kernel
theorem k2_a30_48 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P8 I_a30_48 T_a30) = true := by decide +kernel
theorem w3_a30_48 : (iP4 P8 I_a30_48 T_a30).wf = true := by decide +kernel
theorem k3_a30_48 : check (.cut 2 .leaf .leaf) (iP4 P8 I_a30_48 T_a30) = true := by decide +kernel
theorem bx_a30_48 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_48.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_48.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_48 w0_a30_48 w1_a30_48 w2_a30_48 w3_a30_48 k0_a30_48 k1_a30_48 k2_a30_48 k3_a30_48 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_49 : Iv := ⟨(13/16), (7/8), (18253/20000), (2061/2000), (97333/100000), (4153/20000), (6677/50000), (16989/100000), (27/32)⟩
theorem ok_a30_49 : okI P6 I_a30_49 = true := by decide +kernel
theorem w0_a30_49 : (iP1 P6 I_a30_49 T_a30).wf = true := by decide +kernel
theorem k0_a30_49 : check .leaf (iP1 P6 I_a30_49 T_a30) = true := by decide +kernel
theorem w1_a30_49 : (iP2 P6 I_a30_49 T_a30).wf = true := by decide +kernel
theorem k1_a30_49 : check .leaf (iP2 P6 I_a30_49 T_a30) = true := by decide +kernel
theorem w2_a30_49 : (iP3 P6 I_a30_49 T_a30).wf = true := by decide +kernel
theorem k2_a30_49 : check (.cut 2 .leaf .leaf) (iP3 P6 I_a30_49 T_a30) = true := by decide +kernel
theorem w3_a30_49 : (iP4 P6 I_a30_49 T_a30).wf = true := by decide +kernel
theorem k3_a30_49 : check (.cut 2 .leaf .leaf) (iP4 P6 I_a30_49 T_a30) = true := by decide +kernel
theorem bx_a30_49 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_49.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_49.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_49 w0_a30_49 w1_a30_49 w2_a30_49 w3_a30_49 k0_a30_49 k1_a30_49 k2_a30_49 k3_a30_49 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_50 : Iv := ⟨(3/4), (13/16), (23353/25000), (104961/100000), (19871/20000), (28769/100000), (4153/20000), (4937/20000), (25/32)⟩
theorem ok_a30_50 : okI P3 I_a30_50 = true := by decide +kernel
theorem w0_a30_50 : (iP1 P3 I_a30_50 T_a30).wf = true := by decide +kernel
theorem k0_a30_50 : check .leaf (iP1 P3 I_a30_50 T_a30) = true := by decide +kernel
theorem w1_a30_50 : (iP2 P3 I_a30_50 T_a30).wf = true := by decide +kernel
theorem k1_a30_50 : check .leaf (iP2 P3 I_a30_50 T_a30) = true := by decide +kernel
theorem w2_a30_50 : (iP3 P3 I_a30_50 T_a30).wf = true := by decide +kernel
theorem k2_a30_50 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P3 I_a30_50 T_a30) = true := by decide +kernel
theorem w3_a30_50 : (iP4 P3 I_a30_50 T_a30).wf = true := by decide +kernel
theorem k3_a30_50 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P3 I_a30_50 T_a30) = true := by decide +kernel
theorem bx_a30_50 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_50.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_50.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_50 w0_a30_50 w1_a30_50 w2_a30_50 w3_a30_50 k0_a30_50 k1_a30_50 k2_a30_50 k3_a30_50 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_51 : Iv := ⟨(13/16), (7/8), (98347/100000), (1373/1250), (5213/5000), (4153/20000), (6677/50000), (16989/100000), (27/32)⟩
theorem ok_a30_51 : okI P3 I_a30_51 = true := by decide +kernel
theorem w0_a30_51 : (iP1 P3 I_a30_51 T_a30).wf = true := by decide +kernel
theorem k0_a30_51 : check .leaf (iP1 P3 I_a30_51 T_a30) = true := by decide +kernel
theorem w1_a30_51 : (iP2 P3 I_a30_51 T_a30).wf = true := by decide +kernel
theorem k1_a30_51 : check .leaf (iP2 P3 I_a30_51 T_a30) = true := by decide +kernel
theorem w2_a30_51 : (iP3 P3 I_a30_51 T_a30).wf = true := by decide +kernel
theorem k2_a30_51 : check (.cut 2 .leaf .leaf) (iP3 P3 I_a30_51 T_a30) = true := by decide +kernel
theorem w3_a30_51 : (iP4 P3 I_a30_51 T_a30).wf = true := by decide +kernel
theorem k3_a30_51 : check (.cut 2 .leaf .leaf) (iP4 P3 I_a30_51 T_a30) = true := by decide +kernel
theorem bx_a30_51 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_51.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_51.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_51 w0_a30_51 w1_a30_51 w2_a30_51 w3_a30_51 k0_a30_51 k1_a30_51 k2_a30_51 k3_a30_51 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_52 : Iv := ⟨(3/4), (7/8), (12479/12500), (116197/100000), (108351/100000), (28769/100000), (6677/50000), (20763/100000), (13/16)⟩
theorem ok_a30_52 : okI P4 I_a30_52 = true := by decide +kernel
theorem w0_a30_52 : (iP1 P4 I_a30_52 T_a30).wf = true := by decide +kernel
theorem k0_a30_52 : check .leaf (iP1 P4 I_a30_52 T_a30) = true := by decide +kernel
theorem w1_a30_52 : (iP2 P4 I_a30_52 T_a30).wf = true := by decide +kernel
theorem k1_a30_52 : check .leaf (iP2 P4 I_a30_52 T_a30) = true := by decide +kernel
theorem w2_a30_52 : (iP3 P4 I_a30_52 T_a30).wf = true := by decide +kernel
theorem k2_a30_52 : check .leaf (iP3 P4 I_a30_52 T_a30) = true := by decide +kernel
theorem w3_a30_52 : (iP4 P4 I_a30_52 T_a30).wf = true := by decide +kernel
theorem k3_a30_52 : check .leaf (iP4 P4 I_a30_52 T_a30) = true := by decide +kernel
theorem bx_a30_52 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_52.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_52.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_52 w0_a30_52 w1_a30_52 w2_a30_52 w3_a30_52 k0_a30_52 k1_a30_52 k2_a30_52 k3_a30_52 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_53 : Iv := ⟨(7/8), (1), (8791/10000), (111841/100000), (100591/100000), (6677/50000), (0), (0), (1)⟩
theorem ok_a30_53 : okI P1 I_a30_53 = true := by decide +kernel
theorem w0_a30_53 : (iP1 P1 I_a30_53 T_a30).wf = true := by decide +kernel
theorem k0_a30_53 : check .leaf (iP1 P1 I_a30_53 T_a30) = true := by decide +kernel
theorem w1_a30_53 : (iP2 P1 I_a30_53 T_a30).wf = true := by decide +kernel
theorem k1_a30_53 : check .leaf (iP2 P1 I_a30_53 T_a30) = true := by decide +kernel
theorem w2_a30_53 : (iP3 P1 I_a30_53 T_a30).wf = true := by decide +kernel
theorem k2_a30_53 : check (.cut 2 .leaf (.cut 2 (.cut 0 .leaf .leaf) .leaf)) (iP3 P1 I_a30_53 T_a30) = true := by decide +kernel
theorem w3_a30_53 : (iP4 P1 I_a30_53 T_a30).wf = true := by decide +kernel
theorem k3_a30_53 : check (.cut 2 .leaf .leaf) (iP4 P1 I_a30_53 T_a30) = true := by decide +kernel
theorem bx_a30_53 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_53.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_53.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_53 w0_a30_53 w1_a30_53 w2_a30_53 w3_a30_53 k0_a30_53 k1_a30_53 k2_a30_53 k3_a30_53 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_a30_54 : Iv := ⟨(7/8), (1), (2061/2000), (125561/100000), (114939/100000), (6677/50000), (0), (0), (1)⟩
theorem ok_a30_54 : okI P2 I_a30_54 = true := by decide +kernel
theorem w0_a30_54 : (iP1 P2 I_a30_54 T_a30).wf = true := by decide +kernel
theorem k0_a30_54 : check .leaf (iP1 P2 I_a30_54 T_a30) = true := by decide +kernel
theorem w1_a30_54 : (iP2 P2 I_a30_54 T_a30).wf = true := by decide +kernel
theorem k1_a30_54 : check .leaf (iP2 P2 I_a30_54 T_a30) = true := by decide +kernel
theorem w2_a30_54 : (iP3 P2 I_a30_54 T_a30).wf = true := by decide +kernel
theorem k2_a30_54 : check (.cut 2 .leaf .leaf) (iP3 P2 I_a30_54 T_a30) = true := by decide +kernel
theorem w3_a30_54 : (iP4 P2 I_a30_54 T_a30).wf = true := by decide +kernel
theorem k3_a30_54 : check .leaf (iP4 P2 I_a30_54 T_a30) = true := by decide +kernel
theorem bx_a30_54 {l Y x w1 w2 : ℝ} (M : MsgOk T_a30.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_a30_54.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_a30_54.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_a30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_a30 l Y x w1 w2 :=
  int_sound ok_a30_54 w0_a30_54 w1_a30_54 w2_a30_54 w3_a30_54 k0_a30_54 k1_a30_54 k2_a30_54 k3_a30_54 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_0 : Iv := ⟨(0), (1/1024), (0), (61/25000), (123/100000), (0), (173287/25000), (346573/50000), (1)⟩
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
def I_b30_1 : Iv := ⟨(1/1024), (1/512), (39/25000), (61/12500), (81/25000), (173287/25000), (623833/100000), (3263/500), (3/2048)⟩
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
def I_b30_2 : Iv := ⟨(1/512), (1/256), (313/100000), (39/4000), (323/50000), (623833/100000), (277259/50000), (116657/20000), (3/1024)⟩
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
def I_b30_3 : Iv := ⟨(1/256), (1/128), (313/50000), (1941/100000), (1287/100000), (277259/50000), (121301/25000), (513971/100000), (3/512)⟩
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
def I_b30_4 : Iv := ⟨(1/128), (1/64), (1249/100000), (1923/50000), (1279/50000), (121301/25000), (415889/100000), (27791/6250), (3/256)⟩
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
def I_b30_5 : Iv := ⟨(1/64), (1/32), (621/25000), (7551/100000), (5051/100000), (415889/100000), (173287/50000), (375341/100000), (3/128)⟩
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
def I_b30_6 : Iv := ⟨(1/32), (3/64), (1227/25000), (11123/100000), (1613/20000), (173287/50000), (76507/25000), (324259/100000), (5/128)⟩
theorem ok_b30_6 : okI P0 I_b30_6 = true := by decide +kernel
theorem w0_b30_6 : (iP1 P0 I_b30_6 T_b30).wf = true := by decide +kernel
theorem k0_b30_6 : check (.cut 2 .leaf .leaf) (iP1 P0 I_b30_6 T_b30) = true := by decide +kernel
theorem w1_b30_6 : (iP2 P0 I_b30_6 T_b30).wf = true := by decide +kernel
theorem k1_b30_6 : check (.cut 2 .leaf .leaf) (iP2 P0 I_b30_6 T_b30) = true := by decide +kernel
theorem w2_b30_6 : (iP3 P0 I_b30_6 T_b30).wf = true := by decide +kernel
theorem k2_b30_6 : check (.cut 2 .leaf .leaf) (iP3 P0 I_b30_6 T_b30) = true := by decide +kernel
theorem w3_b30_6 : (iP4 P0 I_b30_6 T_b30).wf = true := by decide +kernel
theorem k3_b30_6 : check (.cut 2 .leaf .leaf) (iP4 P0 I_b30_6 T_b30) = true := by decide +kernel
theorem bx_b30_6 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_6.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_6.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_6 w0_b30_6 w1_b30_6 w2_b30_6 w3_b30_6 k0_b30_6 k1_b30_6 k2_b30_6 k3_b30_6 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_7 : Iv := ⟨(3/64), (1/16), (291/4000), (3643/25000), (10991/100000), (76507/25000), (13863/5000), (290611/100000), (7/128)⟩
theorem ok_b30_7 : okI P0 I_b30_7 = true := by decide +kernel
theorem w0_b30_7 : (iP1 P0 I_b30_7 T_b30).wf = true := by decide +kernel
theorem k0_b30_7 : check (.cut 2 .leaf .leaf) (iP1 P0 I_b30_7 T_b30) = true := by decide +kernel
theorem w1_b30_7 : (iP2 P0 I_b30_7 T_b30).wf = true := by decide +kernel
theorem k1_b30_7 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P0 I_b30_7 T_b30) = true := by decide +kernel
theorem w2_b30_7 : (iP3 P0 I_b30_7 T_b30).wf = true := by decide +kernel
theorem k2_b30_7 : check (.cut 2 .leaf .leaf) (iP3 P0 I_b30_7 T_b30) = true := by decide +kernel
theorem w3_b30_7 : (iP4 P0 I_b30_7 T_b30).wf = true := by decide +kernel
theorem k3_b30_7 : check (.cut 2 .leaf .leaf) (iP4 P0 I_b30_7 T_b30) = true := by decide +kernel
theorem bx_b30_7 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_7.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_7.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_7 w0_b30_7 w1_b30_7 w2_b30_7 w3_b30_7 k0_b30_7 k1_b30_7 k2_b30_7 k3_b30_7 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_8 : Iv := ⟨(1/16), (9/128), (9587/100000), (4063/25000), (12977/100000), (13863/5000), (265481/100000), (67799/25000), (17/256)⟩
theorem ok_b30_8 : okI P0 I_b30_8 = true := by decide +kernel
theorem w0_b30_8 : (iP1 P0 I_b30_8 T_b30).wf = true := by decide +kernel
theorem k0_b30_8 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_b30_8 T_b30) = true := by decide +kernel
theorem w1_b30_8 : (iP2 P0 I_b30_8 T_b30).wf = true := by decide +kernel
theorem k1_b30_8 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P0 I_b30_8 T_b30) = true := by decide +kernel
theorem w2_b30_8 : (iP3 P0 I_b30_8 T_b30).wf = true := by decide +kernel
theorem k2_b30_8 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P0 I_b30_8 T_b30) = true := by decide +kernel
theorem w3_b30_8 : (iP4 P0 I_b30_8 T_b30).wf = true := by decide +kernel
theorem k3_b30_8 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P0 I_b30_8 T_b30) = true := by decide +kernel
theorem bx_b30_8 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_8.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_8.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_8 w0_b30_8 w1_b30_8 w2_b30_8 w3_b30_8 k0_b30_8 k1_b30_8 k2_b30_8 k3_b30_8 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_9 : Iv := ⟨(9/128), (5/64), (10723/100000), (3581/20000), (719/5000), (265481/100000), (50989/20000), (260073/100000), (19/256)⟩
theorem ok_b30_9 : okI P0 I_b30_9 = true := by decide +kernel
theorem w0_b30_9 : (iP1 P0 I_b30_9 T_b30).wf = true := by decide +kernel
theorem k0_b30_9 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_b30_9 T_b30) = true := by decide +kernel
theorem w1_b30_9 : (iP2 P0 I_b30_9 T_b30).wf = true := by decide +kernel
theorem k1_b30_9 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P0 I_b30_9 T_b30) = true := by decide +kernel
theorem w2_b30_9 : (iP3 P0 I_b30_9 T_b30).wf = true := by decide +kernel
theorem k2_b30_9 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P0 I_b30_9 T_b30) = true := by decide +kernel
theorem w3_b30_9 : (iP4 P0 I_b30_9 T_b30).wf = true := by decide +kernel
theorem k3_b30_9 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P0 I_b30_9 T_b30) = true := by decide +kernel
theorem bx_b30_9 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_9.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_9.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_9 w0_b30_9 w1_b30_9 w2_b30_9 w3_b30_9 k0_b30_9 k1_b30_9 k2_b30_9 k3_b30_9 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_10 : Iv := ⟨(5/64), (11/128), (11847/100000), (4883/25000), (3941/25000), (50989/20000), (122707/50000), (50013/20000), (21/256)⟩
theorem ok_b30_10 : okI P0 I_b30_10 = true := by decide +kernel
theorem w0_b30_10 : (iP1 P0 I_b30_10 T_b30).wf = true := by decide +kernel
theorem k0_b30_10 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_b30_10 T_b30) = true := by decide +kernel
theorem w1_b30_10 : (iP2 P0 I_b30_10 T_b30).wf = true := by decide +kernel
theorem k1_b30_10 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P0 I_b30_10 T_b30) = true := by decide +kernel
theorem w2_b30_10 : (iP3 P0 I_b30_10 T_b30).wf = true := by decide +kernel
theorem k2_b30_10 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P0 I_b30_10 T_b30) = true := by decide +kernel
theorem w3_b30_10 : (iP4 P0 I_b30_10 T_b30).wf = true := by decide +kernel
theorem k3_b30_10 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP4 P0 I_b30_10 T_b30) = true := by decide +kernel
theorem bx_b30_10 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_10.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_10.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_10 w0_b30_10 w1_b30_10 w2_b30_10 w3_b30_10 k0_b30_10 k1_b30_10 k2_b30_10 k3_b30_10 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_11 : Iv := ⟨(11/128), (3/32), (6479/50000), (5283/25000), (1713/10000), (122707/50000), (236713/100000), (30121/12500), (23/256)⟩
theorem ok_b30_11 : okI P0 I_b30_11 = true := by decide +kernel
theorem w0_b30_11 : (iP1 P0 I_b30_11 T_b30).wf = true := by decide +kernel
theorem k0_b30_11 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_b30_11 T_b30) = true := by decide +kernel
theorem w1_b30_11 : (iP2 P0 I_b30_11 T_b30).wf = true := by decide +kernel
theorem k1_b30_11 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP2 P0 I_b30_11 T_b30) = true := by decide +kernel
theorem w2_b30_11 : (iP3 P0 I_b30_11 T_b30).wf = true := by decide +kernel
theorem k2_b30_11 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P0 I_b30_11 T_b30) = true := by decide +kernel
theorem w3_b30_11 : (iP4 P0 I_b30_11 T_b30).wf = true := by decide +kernel
theorem k3_b30_11 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP4 P0 I_b30_11 T_b30) = true := by decide +kernel
theorem bx_b30_11 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_11.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_11.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_11 w0_b30_11 w1_b30_11 w2_b30_11 w3_b30_11 k0_b30_11 k1_b30_11 k2_b30_11 k3_b30_11 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_12 : Iv := ⟨(3/32), (7/64), (14057/100000), (20319/100000), (8619/50000), (236713/100000), (110649/50000), (228707/100000), (13/128)⟩
theorem ok_b30_12 : okI P1 I_b30_12 = true := by decide +kernel
theorem w0_b30_12 : (iP1 P1 I_b30_12 T_b30).wf = true := by decide +kernel
theorem k0_b30_12 : check (.cut 2 .leaf .leaf) (iP1 P1 I_b30_12 T_b30) = true := by decide +kernel
theorem w1_b30_12 : (iP2 P1 I_b30_12 T_b30).wf = true := by decide +kernel
theorem k1_b30_12 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P1 I_b30_12 T_b30) = true := by decide +kernel
theorem w2_b30_12 : (iP3 P1 I_b30_12 T_b30).wf = true := by decide +kernel
theorem k2_b30_12 : check (.cut 2 .leaf .leaf) (iP3 P1 I_b30_12 T_b30) = true := by decide +kernel
theorem w3_b30_12 : (iP4 P1 I_b30_12 T_b30).wf = true := by decide +kernel
theorem k3_b30_12 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P1 I_b30_12 T_b30) = true := by decide +kernel
theorem bx_b30_12 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_12.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_12.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_12 w0_b30_12 w1_b30_12 w2_b30_12 w3_b30_12 k0_b30_12 k1_b30_12 k2_b30_12 k3_b30_12 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_13 : Iv := ⟨(3/32), (13/128), (17657/100000), (22707/100000), (4043/20000), (236713/100000), (228709/100000), (232629/100000), (25/256)⟩
theorem ok_b30_13 : okI P2 I_b30_13 = true := by decide +kernel
theorem w0_b30_13 : (iP1 P2 I_b30_13 T_b30).wf = true := by decide +kernel
theorem k0_b30_13 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_b30_13 T_b30) = true := by decide +kernel
theorem w1_b30_13 : (iP2 P2 I_b30_13 T_b30).wf = true := by decide +kernel
theorem k1_b30_13 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP2 P2 I_b30_13 T_b30) = true := by decide +kernel
theorem w2_b30_13 : (iP3 P2 I_b30_13 T_b30).wf = true := by decide +kernel
theorem k2_b30_13 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP3 P2 I_b30_13 T_b30) = true := by decide +kernel
theorem w3_b30_13 : (iP4 P2 I_b30_13 T_b30).wf = true := by decide +kernel
theorem k3_b30_13 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP4 P2 I_b30_13 T_b30) = true := by decide +kernel
theorem bx_b30_13 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_13.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_13.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_13 w0_b30_13 w1_b30_13 w2_b30_13 w3_b30_13 k0_b30_13 k1_b30_13 k2_b30_13 k3_b30_13 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_14 : Iv := ⟨(13/128), (7/64), (18997/100000), (22307/100000), (20667/100000), (228709/100000), (110649/50000), (224933/100000), (27/256)⟩
theorem ok_b30_14 : okI P3 I_b30_14 = true := by decide +kernel
theorem w0_b30_14 : (iP1 P3 I_b30_14 T_b30).wf = true := by decide +kernel
theorem k0_b30_14 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P3 I_b30_14 T_b30) = true := by decide +kernel
theorem w1_b30_14 : (iP2 P3 I_b30_14 T_b30).wf = true := by decide +kernel
theorem k1_b30_14 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P3 I_b30_14 T_b30) = true := by decide +kernel
theorem w2_b30_14 : (iP3 P3 I_b30_14 T_b30).wf = true := by decide +kernel
theorem k2_b30_14 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P3 I_b30_14 T_b30) = true := by decide +kernel
theorem w3_b30_14 : (iP4 P3 I_b30_14 T_b30).wf = true := by decide +kernel
theorem k3_b30_14 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P3 I_b30_14 T_b30) = true := by decide +kernel
theorem bx_b30_14 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_14.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_14.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_14 w0_b30_14 w1_b30_14 w2_b30_14 w3_b30_14 k0_b30_14 k1_b30_14 k2_b30_14 k3_b30_14 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_15 : Iv := ⟨(13/128), (7/64), (20869/100000), (24257/100000), (22579/100000), (228709/100000), (110649/50000), (224933/100000), (27/256)⟩
theorem ok_b30_15 : okI P4 I_b30_15 = true := by decide +kernel
theorem w0_b30_15 : (iP1 P4 I_b30_15 T_b30).wf = true := by decide +kernel
theorem k0_b30_15 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_b30_15 T_b30) = true := by decide +kernel
theorem w1_b30_15 : (iP2 P4 I_b30_15 T_b30).wf = true := by decide +kernel
theorem k1_b30_15 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP2 P4 I_b30_15 T_b30) = true := by decide +kernel
theorem w2_b30_15 : (iP3 P4 I_b30_15 T_b30).wf = true := by decide +kernel
theorem k2_b30_15 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP3 P4 I_b30_15 T_b30) = true := by decide +kernel
theorem w3_b30_15 : (iP4 P4 I_b30_15 T_b30).wf = true := by decide +kernel
theorem k3_b30_15 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf)) .leaf) (iP4 P4 I_b30_15 T_b30) = true := by decide +kernel
theorem bx_b30_15 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_15.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_15.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_15 w0_b30_15 w1_b30_15 w2_b30_15 w3_b30_15 k0_b30_15 k1_b30_15 k2_b30_15 k3_b30_15 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_16 : Iv := ⟨(7/64), (1/8), (16219/100000), (716/3125), (19623/100000), (110649/50000), (41589/20000), (214397/100000), (15/128)⟩
theorem ok_b30_16 : okI P1 I_b30_16 = true := by decide +kernel
theorem w0_b30_16 : (iP1 P1 I_b30_16 T_b30).wf = true := by decide +kernel
theorem k0_b30_16 : check (.cut 2 .leaf .leaf) (iP1 P1 I_b30_16 T_b30) = true := by decide +kernel
theorem w1_b30_16 : (iP2 P1 I_b30_16 T_b30).wf = true := by decide +kernel
theorem k1_b30_16 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P1 I_b30_16 T_b30) = true := by decide +kernel
theorem w2_b30_16 : (iP3 P1 I_b30_16 T_b30).wf = true := by decide +kernel
theorem k2_b30_16 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P1 I_b30_16 T_b30) = true := by decide +kernel
theorem w3_b30_16 : (iP4 P1 I_b30_16 T_b30).wf = true := by decide +kernel
theorem k3_b30_16 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP4 P1 I_b30_16 T_b30) = true := by decide +kernel
theorem bx_b30_16 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_16.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_16.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_16 w0_b30_16 w1_b30_16 w2_b30_16 w3_b30_16 k0_b30_16 k1_b30_16 k2_b30_16 k3_b30_16 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_17 : Iv := ⟨(7/64), (15/128), (20319/100000), (11863/50000), (11019/50000), (110649/50000), (214399/100000), (217787/100000), (29/256)⟩
theorem ok_b30_17 : okI P3 I_b30_17 = true := by decide +kernel
theorem w0_b30_17 : (iP1 P3 I_b30_17 T_b30).wf = true := by decide +kernel
theorem k0_b30_17 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P3 I_b30_17 T_b30) = true := by decide +kernel
theorem w1_b30_17 : (iP2 P3 I_b30_17 T_b30).wf = true := by decide +kernel
theorem k1_b30_17 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P3 I_b30_17 T_b30) = true := by decide +kernel
theorem w2_b30_17 : (iP3 P3 I_b30_17 T_b30).wf = true := by decide +kernel
theorem k2_b30_17 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P3 I_b30_17 T_b30) = true := by decide +kernel
theorem w3_b30_17 : (iP4 P3 I_b30_17 T_b30).wf = true := by decide +kernel
theorem k3_b30_17 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P3 I_b30_17 T_b30) = true := by decide +kernel
theorem bx_b30_17 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_17.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_17.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_17 w0_b30_17 w1_b30_17 w2_b30_17 w3_b30_17 k0_b30_17 k1_b30_17 k2_b30_17 k3_b30_17 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b30_18 : Iv := ⟨(7/64), (15/128), (22307/100000), (3223/12500), (12031/50000), (110649/50000), (214399/100000), (217787/100000), (29/256)⟩
theorem ok_b30_18 : okI P4 I_b30_18 = true := by decide +kernel
theorem w0_b30_18 : (iP1 P4 I_b30_18 T_b30).wf = true := by decide +kernel
theorem k0_b30_18 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_b30_18 T_b30) = true := by decide +kernel
theorem w1_b30_18 : (iP2 P4 I_b30_18 T_b30).wf = true := by decide +kernel
theorem k1_b30_18 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P4 I_b30_18 T_b30) = true := by decide +kernel
theorem w2_b30_18 : (iP3 P4 I_b30_18 T_b30).wf = true := by decide +kernel
theorem k2_b30_18 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP3 P4 I_b30_18 T_b30) = true := by decide +kernel
theorem w3_b30_18 : (iP4 P4 I_b30_18 T_b30).wf = true := by decide +kernel
theorem k3_b30_18 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf)) .leaf) (iP4 P4 I_b30_18 T_b30) = true := by decide +kernel
theorem bx_b30_18 {l Y x w1 w2 : ℝ} (M : MsgOk T_b30.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b30_18.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b30_18.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b30.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b30 l Y x w1 w2 :=
  int_sound ok_b30_18 w0_b30_18 w1_b30_18 w2_b30_18 w3_b30_18 k0_b30_18 k1_b30_18 k2_b30_18 k3_b30_18 M lo hi Y0 he0 he1 x0 x1 hr hw
end FPL.Disp.Mixed.Window
