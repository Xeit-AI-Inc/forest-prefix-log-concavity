import FPL.Bridge
import FPL.Case4
import FPL.Case5.Below
import FPL.Case5.Lines
import FPL.Case5.Test.Inhabit
import FPL.Coin.Fourier
import FPL.Coin.Gauss
import FPL.Coin.Kernel
import FPL.Coin.LocalLimit
import FPL.Coin.LowStep
import FPL.Coin.OneStep
import FPL.Coin.Pair
import FPL.Coin.Pointwise
import FPL.Coin.Uses
import FPL.Coin.Window
import FPL.Coins.Base
import FPL.Coins.Basic
import FPL.Coins.Graph
import FPL.Coins.Mean
import FPL.Coins.Moments
import FPL.Coins.Tower
import FPL.Coins.Variance
import FPL.Defs
import FPL.Disp.Cert.Joint.A1
import FPL.Disp.Cert.Joint.A2
import FPL.Disp.Cert.Joint.A3
import FPL.Disp.Cert.Joint.S1
import FPL.Disp.Cert.Joint.S2
import FPL.Disp.Cert.Joint.S3
import FPL.Disp.Cert.Joint.S4
import FPL.Disp.Cert.Joint.Theta1
import FPL.Disp.Cert.Joint.Theta2
import FPL.Disp.Cert.Low
import FPL.Disp.Cert.Mixed.C_000
import FPL.Disp.Cert.Mixed.C_001
import FPL.Disp.Cert.Mixed.C_002
import FPL.Disp.Cert.Mixed.C_003
import FPL.Disp.Cert.Mixed.C_004
import FPL.Disp.Cert.Mixed.C_005
import FPL.Disp.Cert.Mixed.C_006
import FPL.Disp.Cert.Mixed.C_007
import FPL.Disp.Cert.Mixed.C_008
import FPL.Disp.Cert.Mixed.C_009
import FPL.Disp.Cert.Mixed.C_010
import FPL.Disp.Cert.Mixed.C_011
import FPL.Disp.Cert.Mixed.C_012
import FPL.Disp.Cert.Mixed.C_013
import FPL.Disp.Cert.Mixed.C_014
import FPL.Disp.Cert.Mixed.C_015
import FPL.Disp.Cert.Mixed.C_016
import FPL.Disp.Cert.Mixed.C_017
import FPL.Disp.Cert.Mixed.C_018
import FPL.Disp.Cert.Mixed.C_019
import FPL.Disp.Cert.Mixed.C_020
import FPL.Disp.Cert.Mixed.C_021
import FPL.Disp.Cert.Mixed.C_022
import FPL.Disp.Cert.Mixed.C_023
import FPL.Disp.Cert.Mixed.C_024
import FPL.Disp.Cert.Mixed.C_025
import FPL.Disp.Cert.Mixed.C_026
import FPL.Disp.Cert.Mixed.C_027
import FPL.Disp.Cert.Mixed.C_028
import FPL.Disp.Cert.Mixed.C_029
import FPL.Disp.Cert.Mixed.C_030
import FPL.Disp.Cert.Mixed.C_031
import FPL.Disp.Cert.Mixed.C_032
import FPL.Disp.Cert.Mixed.C_033
import FPL.Disp.Cert.Mixed.C_034
import FPL.Disp.Cert.Mixed.C_035
import FPL.Disp.Cert.Mixed.C_036
import FPL.Disp.Cert.Mixed.C_037
import FPL.Disp.Cert.Mixed.C_038
import FPL.Disp.Cert.Mixed.C_039
import FPL.Disp.Cert.Mixed.C_040
import FPL.Disp.Cert.MixedLow.C_000
import FPL.Disp.Cert.MixedLow.C_001
import FPL.Disp.Cert.MixedLow.C_002
import FPL.Disp.Cert.MixedLow.C_003
import FPL.Disp.Cert.MixedLow.C_004
import FPL.Disp.Cert.MixedLow.C_005
import FPL.Disp.Cert.MixedLow.C_006
import FPL.Disp.Cert.MixedLow.C_007
import FPL.Disp.Cert.MixedLow.C_008
import FPL.Disp.Cert.MixedLow.C_009
import FPL.Disp.Cert.MixedLow.C_010
import FPL.Disp.Cert.PolyPos
import FPL.Disp.Forms
import FPL.Disp.Joint.Cert
import FPL.Disp.Joint.Core
import FPL.Disp.Joint.Gen
import FPL.Disp.Joint.Main
import FPL.Disp.Joint.Parts
import FPL.Disp.Joint.Pieces
import FPL.Disp.LowActivity
import FPL.Disp.Mixed.Assemble
import FPL.Disp.Mixed.Core
import FPL.Disp.Mixed.Data
import FPL.Disp.Mixed.Gen
import FPL.Disp.Mixed.Line
import FPL.Disp.Mixed.Low
import FPL.Disp.Mixed.LowData
import FPL.Disp.Mixed.Pointwise
import FPL.Disp.Mixed.Window
import FPL.Disp.Potential
import FPL.Disp.Prices
import FPL.HardCore.Basic
import FPL.HardCore.Core.Coins
import FPL.HardCore.Core.Defs
import FPL.HardCore.Core.Excess
import FPL.HardCore.Core.Recursion
import FPL.HardCore.Core.Rooting
import FPL.HardCore.Core.Toggle
import FPL.HardCore.Core.Variance
import FPL.HardCore.Innovations
import FPL.HardCore.Law
import FPL.HardCore.Recursion
import FPL.HardCore.Root
import FPL.HardCore.Rooting
import FPL.HardCore.Subtree
import FPL.HardCore.Telescope
import FPL.HardCore.TwoState
import FPL.Proof
import FPL.Rank
import FPL.Rows.Base
import FPL.Rows.Check
import FPL.Rows.Core
import FPL.Rows.Criterion
import FPL.Rows.Defs
import FPL.Rows.High.Check
import FPL.Rows.High.Form
import FPL.Rows.High.J0
import FPL.Rows.High.J1
import FPL.Rows.High.J10
import FPL.Rows.High.J2
import FPL.Rows.High.J3
import FPL.Rows.High.J4
import FPL.Rows.High.J5
import FPL.Rows.High.J6
import FPL.Rows.High.J7
import FPL.Rows.High.J8
import FPL.Rows.High.J9
import FPL.Rows.High.K0
import FPL.Rows.High.K1
import FPL.Rows.High.K2
import FPL.Rows.High.L0
import FPL.Rows.High.L1
import FPL.Rows.High.L2
import FPL.Rows.High.L3
import FPL.Rows.High.L4
import FPL.Rows.High.L5
import FPL.Rows.High.L6
import FPL.Rows.High.L7
import FPL.Rows.High.L8
import FPL.Rows.High.Link
import FPL.Rows.High.S0
import FPL.Rows.High.S1
import FPL.Rows.High.S2
import FPL.Rows.High.S3
import FPL.Rows.High.S4
import FPL.Rows.High.S5
import FPL.Rows.High.S6
import FPL.Rows.High.S9
import FPL.Rows.High.Table
import FPL.Rows.High.Unified
import FPL.Rows.Kernel1
import FPL.Rows.Kernel2
import FPL.Rows.LawLemmas
import FPL.Rows.Lemmas
import FPL.Rows.Low.Cover
import FPL.Rows.Low.Defs
import FPL.Rows.RowLemma
import FPL.Rows.Rows
import FPL.Rows.Setup
import FPL.Rows.Sound1
import FPL.Rows.Sound2
import FPL.Rows.Sound3
import FPL.Rows.Sound4
import FPL.Rows.Vec
import FPL.Rows.VecSound
import FPL.Setting
import FPL.Situation
import FPL.Size.Basic
import FPL.Size.Defs
import FPL.Size.Formula
import FPL.Size.RayBox
import FPL.Size.RayCover
import FPL.Size.RayCubic
import FPL.Size.RayForm
import FPL.Size.RayGrid
import FPL.Size.RayGrid1
import FPL.Size.RayGrid2
import FPL.Size.RayLog
import FPL.Size.RayPoly
import FPL.Size.RayPrice
import FPL.Size.RayTransfer
import FPL.Size.S9
import FPL.Size.S9Final
import FPL.Sparse.A
import FPL.Sparse.Basic
import FPL.Sparse.Census.All
import FPL.Sparse.Census.Core
import FPL.Sparse.Census.Forests
import FPL.Sparse.Census.Items
import FPL.Sparse.Census.LogConcave
import FPL.Sparse.Census.Sound
import FPL.Sparse.Cert.Census.Run0
import FPL.Sparse.Cert.Census.Run1
import FPL.Sparse.Cert.Census.Run10
import FPL.Sparse.Cert.Census.Run11
import FPL.Sparse.Cert.Census.Run12
import FPL.Sparse.Cert.Census.Run13
import FPL.Sparse.Cert.Census.Run14
import FPL.Sparse.Cert.Census.Run15
import FPL.Sparse.Cert.Census.Run2
import FPL.Sparse.Cert.Census.Run3
import FPL.Sparse.Cert.Census.Run4
import FPL.Sparse.Cert.Census.Run5
import FPL.Sparse.Cert.Census.Run6
import FPL.Sparse.Cert.Census.Run7
import FPL.Sparse.Cert.Census.Run8
import FPL.Sparse.Cert.Census.Run9
import FPL.Sparse.Counts
import FPL.Sparse.Gaps
import FPL.Sparse.IndepPoly
import FPL.Sparse.Product
import FPL.Sparse.Slab1
import FPL.Sparse.Slab2
import FPL.Sparse.Slab3
import FPL.Sparse.Small
import FPL.Statement
import FPL.Strict
import FPL.Tail
import FPL.Vac.Basic
import FPL.Vac.Dense.Closed
import FPL.Vac.Dense.Hyp
import FPL.Vac.Dense.Quad
import FPL.Vac.Dense.VacDense
import FPL.Vac.Interval
import FPL.Vac.Low
import FPL.Vac.Main
import FPL.Vac.Prod
import FPL.Vac.Roots
import FPL.Vac.S5
import FPL.Vac.Scal
import FPL.Width.AC
import FPL.Width.Basic
import FPL.Width.Elem
import FPL.Width.Main
import FPL.Width.Step
import FPL.Width.Telescoped
import FPL.Width.Tree
/-!
# Audit of the whole project

What is printed when this file is compiled:

1. for every numbered statement of the written proof, the line of `#print axioms`;
2. one line `FPL audit: ...` from a pass over **every** declaration of **every** module `FPL.*`: the number of
   modules and declarations, and all the axioms that any of them depends on.  The pass fails (and with it the build)
   if it reaches anything among the axioms other than `propext`, `Classical.choice`, `Quot.sound`;
3. one line `FPL uses: ...` for every theorem of the tables: whether the last theorem, `FPL.Bridge.theoremS_strict_ncard`,
   depends on it
   (a walk through every constant that its proof uses, directly or not);
4. two lines `FPL road ...`: the modules of the project that hold a constant the last theorem depends on, with the
   number of these constants, and the modules that hold none;
5. one line `FPL avoids: ...` for each constant or namespace that the last theorem must not reach.

This file imports every module of the project.

S is claimed, not established.  The audit says what Lean's kernel accepted, and from what.
-/

open Lean Elab Command

namespace FPL.Audit

/-- Walk through everything a constant depends on; `seen` is shared between all the starting points. -/
partial def visit (env : Environment) (c : Name) : StateM (NameSet × Array Name) Unit := do
  if (← get).1.contains c then return
  modify fun (s, a) => (s.insert c, a)
  match env.find? c with
  | some ci =>
    if ci matches .axiomInfo .. then modify fun (s, a) => (s, a.push c)
    for d in ci.getUsedConstantsAsSet do visit env d
  | none => pure ()

/-- All declarations of the modules `FPL.*`, and the axioms they depend on. -/
elab "#fpl_audit" : command => do
  let env ← getEnv
  let names := env.header.moduleNames
  let roots := env.constants.fold (init := (#[] : Array Name)) fun acc n _ =>
    match env.getModuleIdxFor? n with
    | some i => if (`FPL).isPrefixOf names[i.toNat]! then acc.push n else acc
    | none => acc
  let nmod := (names.filter fun m => (`FPL).isPrefixOf m).size
  let (_, (_, ax)) := (roots.forM (visit env)).run ({}, #[])
  let ax := ax.qsort (fun a b => a.toString < b.toString)
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let bad := ax.filter fun a => !standard.contains a
  logInfo m!"FPL audit: {nmod} modules, {roots.size} declarations, axioms reached: {ax.toList}"
  unless bad.isEmpty do
    throwError "FPL audit FAILED: axioms beyond the three standard ones: {bad.toList}"

/-- If the proof of a theorem is one application of a constant of the project (an `alias`, or a statement of the
project that calls the lemma which holds the proof), that constant. -/
partial def wrapped (env : Environment) (e : Expr) : Option Name :=
  match e with
  | .lam _ _ b _ => wrapped env b
  | .mdata _ b => wrapped env b
  | _ => match e.getAppFn with
    | .const m _ => match env.getModuleIdxFor? m with
      | some i => if (`FPL).isPrefixOf env.header.moduleNames[i.toNat]! then some m else none
      | none => none
    | _ => none

/-- Does the constant `c` depend on each of the constants listed?  One line for each: `uses`, or `uses ... through M`
if `c` does not depend on the theorem itself and the proof of the theorem is one application of `M`, on which `c`
depends, or `does not use`. -/
elab "#fpl_uses " c:ident " [" ns:ident,* "]" : command => do
  let env ← getEnv
  let (_, (seen, _)) := (visit env c.getId).run ({}, #[])
  for n in ns.getElems do
    unless env.contains n.getId do throwError "FPL uses: unknown constant {n.getId}"
    if seen.contains n.getId then logInfo m!"FPL uses: {c.getId} uses {n.getId}"
    else
      let w := (env.find? n.getId).bind (fun ci => ci.value? (allowOpaque := true)) |>.bind (wrapped env)
      match w with
      | some m =>
        if seen.contains m then logInfo m!"FPL uses: {c.getId} uses {n.getId} through {m}"
        else logInfo m!"FPL uses: {c.getId} does not use {n.getId}"
      | none => logInfo m!"FPL uses: {c.getId} does not use {n.getId}"

/-- The modules of the project that hold a constant on which `c` depends, each with the number of these constants,
and the modules that hold none. -/
elab "#fpl_road " c:ident : command => do
  let env ← getEnv
  let (_, (seen, _)) := (visit env c.getId).run ({}, #[])
  let names := env.header.moduleNames
  let mut cnt : Std.HashMap Name Nat := {}
  for n in seen.toList do
    match env.getModuleIdxFor? n with
    | some i =>
      let m := names[i.toNat]!
      if (`FPL).isPrefixOf m then cnt := cnt.insert m (cnt.getD m 0 + 1)
    | none => pure ()
  let all := (names.filter fun m => (`FPL).isPrefixOf m).qsort (fun a b => a.toString < b.toString)
  let out := " ".intercalate ((all.filter fun m => !cnt.contains m).toList.map toString)
  let hit := " ".intercalate ((all.filter fun m => cnt.contains m).toList.map fun m => s!"{m}={cnt.getD m 0}")
  logInfo m!"FPL road: {c.getId} reaches {cnt.size} of {all.size} modules; not reached: {out} ;"
  logInfo m!"FPL road counts: {hit} ;"

/-- Does `c` depend on a constant with one of these names, or on a constant below one of them (a namespace)?  One
line for each; first of all, whether `c` depends on a proof that was left open. -/
elab "#fpl_avoids " c:ident " [" ns:ident,* "]" : command => do
  let env ← getEnv
  let (_, (seen, _)) := (visit env c.getId).run ({}, #[])
  let seenL := seen.toList
  let hole := Name.mkSimple ("sor" ++ "ryAx")
  if seen.contains hole then logInfo m!"FPL avoids: {c.getId} REACHES a proof left open"
  else logInfo m!"FPL avoids: {c.getId} does not reach a proof left open"
  for n in ns.getElems do
    let p := n.getId
    let known := env.constants.fold (init := false) fun acc k _ => acc || p.isPrefixOf k
    match seenL.find? (fun k => p.isPrefixOf k) with
    | some k => logInfo m!"FPL avoids: {c.getId} REACHES {p} ({k})"
    | none =>
      if known then logInfo m!"FPL avoids: {c.getId} does not reach {p}"
      else logInfo m!"FPL avoids: {c.getId} does not reach {p} (the project has no constant of this name)"

/-- One block for each constant listed, and for each definition, structure or inductive type of the project that one of
these statements uses, directly or not: its name, the hash of its type (and of its value, for a definition) and, for the
names after `shown` and for every definition of the statement of Theorem S, the text. -/
elab "#fpl_pin " "[" ns:ident,* "]" " shown " "[" ss:ident,* "]" : command => do
  let env ← getEnv
  let mine (n : Name) : Bool := match env.getModuleIdxFor? n with
    | some i => (`FPL).isPrefixOf env.header.moduleNames[i.toNat]!
    | none => false
  let mut todo : List Name := ns.getElems.toList.map (·.getId)
  let shown : NameSet := ss.getElems.foldl (fun s n => s.insert n.getId) {}
  -- the definitions under the statement of Theorem S are written out too
  let mut core : NameSet := {}
  let mut front : List Name := [`FPL.TheoremS]
  while !front.isEmpty do
    let n := front.head!; front := front.tail!
    if core.contains n then continue
    core := core.insert n
    match env.find? n with
    | some (.defnInfo d) => for u in d.type.getUsedConstants ++ d.value.getUsedConstants do
                              if mine u then front := u :: front
    | _ => pure ()
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!; todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "FPL pin: unknown constant {n}"
    let mut uses : Array Name := ci.type.getUsedConstants
    let mut h : String := s!"{ci.type.hash}"
    match ci with
    | .defnInfo d => uses := uses ++ d.value.getUsedConstants; h := h ++ s!" {d.value.hash}"
    | .inductInfo d => uses := uses ++ d.ctors.toArray
    | _ => pure ()
    for u in uses do
      if mine u then
        match env.find? u with
        | some (.thmInfo _) => pure ()
        | some _ => todo := u :: todo
        | none => pure ()
    let mut text : String := ""
    -- Show numeric constants and row lists as well as functions. Keep both hashes.
    let machine := n.isInternalDetail || env.isProjectionFn n || isAuxRecursor env n
    let defText := !machine && (match ci with
      | .defnInfo _ => true
      | .ctorInfo c => c.type.isForall
      | _ => false)
    if shown.contains n || core.contains n || defText then
      let t ← liftTermElabM <| withOptions (fun o => (o.setBool `pp.fullNames true)) <| Meta.ppExpr ci.type
      text := "
  : " ++ t.pretty 110
      if core.contains n || defText then
        if let .defnInfo d := ci then
          let v ← liftTermElabM <| withOptions (fun o => (o.setBool `pp.fullNames true)) <| Meta.ppExpr d.value
          text := text ++ "
  := " ++ v.pretty 110
    logInfo m!"FPL pin: {n} {h}{text}
FPL pin end"

end FPL.Audit

#print axioms FPL.Bridge.theoremS_strict_ncard
#print axioms FPL.Bridge.barrier_strict_ncard
#print axioms FPL.rank_below_cutoff
#print axioms FPL.coins_law
#print axioms FPL.cnt_eq_sum_choose
#print axioms FPL.sum_indSets_eq_coins
#print axioms FPL.variance_split
#print axioms FPL.logConcave_of_mean_kernel_pos
#print axioms FPL.mean_kernel_eq
#print axioms FPL.logConcave_of_coins
#print axioms FPL.HardCore.Core.ex_occ
#print axioms FPL.HardCore.rho_r_bounds
#print axioms FPL.HardCore.marginal_eq
#print axioms FPL.HardCore.root_recursion
#print axioms FPL.HardCore.cond_prob_root
#print axioms FPL.HardCore.prob_root_of_subtree
#print axioms FPL.HardCore.exists_rooting
#print axioms FPL.HardCore.exists_activity_mean
#print axioms FPL.HardCore.mean_strictMono
#print axioms FPL.HardCore.mean_le
#print axioms FPL.HardCore.cov_eq_sum_innovations
#print axioms FPL.HardCore.exists_heaviest
#print axioms FPL.HardCore.half_mean_le_heaviest
#print axioms FPL.HardCore.classL_of_heaviest
#print axioms FPL.HardCore.heaviest_eq_sum_excess
#print axioms FPL.telescope
#print axioms FPL.HardCore.two_state
#print axioms FPL.Sparse.slab_inequality
#print axioms FPL.Sparse.logConcave_of_many_vertices
#print axioms FPL.Sparse.n0_values
#print axioms FPL.Sparse.n0_lt
#print axioms FPL.Sparse.dense_of_few_vertices
#print axioms FPL.product_lemma
#print axioms FPL.conv_nonneg
#print axioms FPL.noGaps_conv
#print axioms FPL.Strict.conv
#print axioms FPL.Strict.logConcave
#print axioms FPL.Sparse.LogConcave.mul_closed
#print axioms FPL.Sparse.rank_le_five_strict
#print axioms FPL.Sparse.Census.forest_le_18
#print axioms FPL.Sparse.logConcave_of_small_components
#print axioms FPL.Disp.var_two_le
#print axioms FPL.Disp.var_le_of_potential
#print axioms FPL.Disp.theta_le_low
#print axioms FPL.Width.var_free_le_mean_free
#print axioms FPL.Width.width_of_rooting
#print axioms FPL.Vac.vacancy_exp
#print axioms FPL.Vac.vacancy
#print axioms FPL.Vac.aex_low
#print axioms FPL.Vac.aex_dense
#print axioms FPL.Vac.aex_ge_simple
#print axioms FPL.Vac.th_ge_simple
#print axioms FPL.Vac.hyp_simple
#print axioms FPL.Vac.vacancy_closed
#print axioms FPL.Disp.var_le
#print axioms FPL.quadPrice_add_le
#print axioms FPL.Disp.Mixed.prices_ok
#print axioms FPL.Disp.Joint.prices_ok
#print axioms FPL.Disp.mixed_of_cond
#print axioms FPL.Disp.theta_omega
#print axioms FPL.Disp.joint_fifth
#print axioms FPL.Disp.Joint.Theta1.theta_bound
#print axioms FPL.Disp.Joint.Theta2.theta_bound
#print axioms FPL.Disp.mixed_line
#print axioms FPL.Disp.Mixed.mixed_line
#print axioms FPL.Disp.Mixed.cert_le
#print axioms FPL.Disp.Mixed.cert_low_le
#print axioms FPL.Disp.Mixed.Window.mixed_window
#print axioms FPL.Disp.Mixed.Low.mixed_low
#print axioms FPL.Size.mean_ge_of_potential
#print axioms FPL.Size.SizeOK.of_le
#print axioms FPL.Size.size_formula
#print axioms FPL.Coin.K_identity
#print axioms FPL.Coin.pointwise
#print axioms FPL.Coin.coin_step
#print axioms FPL.Coin.coin_low
#print axioms FPL.Coin.pK_pos_low18
#print axioms FPL.Coin.coin_dense
#print axioms FPL.Coin.pK_pos_dense_one
#print axioms FPL.Rows.row_lemma
#print axioms FPL.Rows.row_on_cell
#print axioms FPL.Rows.mean_pos
#print axioms FPL.Rows.rowCost_convex
#print axioms FPL.Rows.floor_rule
#print axioms FPL.Rows.High.pos_of_valid
#print axioms FPL.Rows.High.low_rows_at
#print axioms FPL.Rows.High.low_count
#print axioms FPL.Rows.High.buffer_of_block
#print axioms FPL.Rows.High.theta_decr
#print axioms FPL.Rows.Low.startOK_sound
#print axioms FPL.Rows.Low.region_far
#print axioms FPL.Rows.Dual.cellsK_sound
#print axioms FPL.Rows.Dual.cellK_sound
#print axioms FPL.Rows.valid_on_cell
#print axioms FPL.Rows.High.sep_rows_at
#print axioms FPL.Rows.High.joint_rows_at
#print axioms FPL.Rows.High.dom_empty
#print axioms FPL.Rows.High.row_count
#print axioms FPL.Rows.High.rowOK_sound
#print axioms FPL.Rows.High.row_at_of_block
#print axioms FPL.Vac.piece_sound
#print axioms FPL.room_at_40
#print axioms FPL.Sit.unified
#print axioms FPL.Sit.low_large
#print axioms FPL.Sit.low_table
#print axioms FPL.Sit.star
#print axioms FPL.Case5.large
#print axioms FPL.Case5.separate
#print axioms FPL.Case5.mixed
#print axioms FPL.Case5.dom
#print axioms FPL.Case5.vac_row
#print axioms FPL.theoremS_strict
#print axioms FPL.theoremS
#print axioms FPL.Rows.High.ok_l0
#print axioms FPL.Rows.High.ok_l1
#print axioms FPL.Rows.High.ok_l2
#print axioms FPL.Rows.High.ok_l3
#print axioms FPL.Rows.High.ok_l4
#print axioms FPL.Rows.High.ok_l5
#print axioms FPL.Rows.High.ok_l6
#print axioms FPL.Rows.High.ok_l7
#print axioms FPL.Rows.High.ok_l8
#print axioms FPL.Rows.High.ok_s0
#print axioms FPL.Rows.High.ok_s1
#print axioms FPL.Rows.High.ok_s2
#print axioms FPL.Rows.High.ok_s3
#print axioms FPL.Rows.High.ok_s4
#print axioms FPL.Rows.High.ok_s5
#print axioms FPL.Rows.High.ok_s6
#print axioms FPL.Rows.High.ok_s9
#print axioms FPL.Rows.High.ok_j0
#print axioms FPL.Rows.High.ok_j1
#print axioms FPL.Rows.High.ok_j2
#print axioms FPL.Rows.High.ok_j3
#print axioms FPL.Rows.High.ok_j4
#print axioms FPL.Rows.High.ok_j5
#print axioms FPL.Rows.High.ok_j6
#print axioms FPL.Rows.High.ok_j7
#print axioms FPL.Rows.High.ok_j8
#print axioms FPL.Rows.High.ok_j9
#print axioms FPL.Rows.High.ok_j10
#print axioms FPL.Rows.High.ok_k0
#print axioms FPL.Rows.High.ok_k1
#print axioms FPL.Rows.High.ok_k2
#print axioms FPL.Bridge.theoremS_ncard
#print axioms FPL.Bridge.theoremS_iff_mathlib
#print axioms FPL.Bridge.cnt_eq_ncard
#print axioms FPL.Bridge.alpha_eq_indepNum
#print axioms FPL.Bridge.cutoff_eq
#print axioms FPL.Bridge.tail_mathlib
#print axioms FPL.Bridge.problem_6_3
#print axioms FPL.cnt_succ_le_of_cutoff_le
#print axioms FPL.unimodal_of_prefix_logConcave
#print axioms FPL.unimodal_of_theoremS
#print axioms FPL.Sparse.s4_n0_spec
#print axioms FPL.Sparse.Small.factor
#print axioms FPL.HardCore.Core.cov_eq_sum
#print axioms FPL.HardCore.Core.heaviest_eq_sum_excess
#print axioms FPL.Sparse.s4_1
#print axioms FPL.Case5.core_inhabited
#print axioms FPL.Case5.below_inhabited
#print axioms FPL.Case5.low_core_inhabited
#print axioms FPL.Case5.sit_exists

#fpl_audit

#fpl_uses FPL.Bridge.theoremS_strict_ncard [FPL.Bridge.barrier_strict_ncard,
  FPL.rank_below_cutoff,
  FPL.coins_law,
  FPL.cnt_eq_sum_choose,
  FPL.sum_indSets_eq_coins,
  FPL.variance_split,
  FPL.logConcave_of_mean_kernel_pos,
  FPL.mean_kernel_eq,
  FPL.logConcave_of_coins,
  FPL.HardCore.Core.ex_occ,
  FPL.HardCore.rho_r_bounds,
  FPL.HardCore.marginal_eq,
  FPL.HardCore.root_recursion,
  FPL.HardCore.cond_prob_root,
  FPL.HardCore.prob_root_of_subtree,
  FPL.HardCore.exists_rooting,
  FPL.HardCore.exists_activity_mean,
  FPL.HardCore.mean_strictMono,
  FPL.HardCore.mean_le,
  FPL.HardCore.cov_eq_sum_innovations,
  FPL.HardCore.exists_heaviest,
  FPL.HardCore.half_mean_le_heaviest,
  FPL.HardCore.classL_of_heaviest,
  FPL.HardCore.heaviest_eq_sum_excess,
  FPL.telescope,
  FPL.HardCore.two_state,
  FPL.Sparse.slab_inequality,
  FPL.Sparse.logConcave_of_many_vertices,
  FPL.Sparse.n0_values,
  FPL.Sparse.n0_lt,
  FPL.Sparse.dense_of_few_vertices,
  FPL.product_lemma,
  FPL.conv_nonneg,
  FPL.noGaps_conv,
  FPL.Strict.conv,
  FPL.Strict.logConcave,
  FPL.Sparse.LogConcave.mul_closed,
  FPL.Sparse.rank_le_five_strict,
  FPL.Sparse.Census.forest_le_18,
  FPL.Sparse.logConcave_of_small_components,
  FPL.Disp.var_two_le,
  FPL.Disp.var_le_of_potential,
  FPL.Disp.theta_le_low,
  FPL.Width.var_free_le_mean_free,
  FPL.Width.width_of_rooting,
  FPL.Vac.vacancy_exp,
  FPL.Vac.vacancy,
  FPL.Vac.aex_low,
  FPL.Vac.aex_dense,
  FPL.Vac.aex_ge_simple,
  FPL.Vac.th_ge_simple,
  FPL.Vac.hyp_simple,
  FPL.Vac.vacancy_closed,
  FPL.Disp.var_le,
  FPL.quadPrice_add_le,
  FPL.Disp.Mixed.prices_ok,
  FPL.Disp.Joint.prices_ok,
  FPL.Disp.mixed_of_cond,
  FPL.Disp.theta_omega,
  FPL.Disp.joint_fifth,
  FPL.Disp.Joint.Theta1.theta_bound,
  FPL.Disp.Joint.Theta2.theta_bound,
  FPL.Disp.mixed_line,
  FPL.Disp.Mixed.mixed_line,
  FPL.Disp.Mixed.cert_le,
  FPL.Disp.Mixed.cert_low_le,
  FPL.Disp.Mixed.Window.mixed_window,
  FPL.Disp.Mixed.Low.mixed_low,
  FPL.Size.mean_ge_of_potential,
  FPL.Size.SizeOK.of_le,
  FPL.Size.size_formula,
  FPL.Coin.K_identity,
  FPL.Coin.pointwise,
  FPL.Coin.coin_step,
  FPL.Coin.coin_low,
  FPL.Coin.pK_pos_low18,
  FPL.Coin.coin_dense,
  FPL.Coin.pK_pos_dense_one,
  FPL.Rows.row_lemma,
  FPL.Rows.row_on_cell,
  FPL.Rows.mean_pos,
  FPL.Rows.rowCost_convex,
  FPL.Rows.floor_rule,
  FPL.Rows.High.pos_of_valid,
  FPL.Rows.High.low_rows_at,
  FPL.Rows.High.low_count,
  FPL.Rows.High.buffer_of_block,
  FPL.Rows.High.theta_decr,
  FPL.Rows.Low.startOK_sound,
  FPL.Rows.Low.region_far,
  FPL.Rows.Dual.cellsK_sound,
  FPL.Rows.Dual.cellK_sound,
  FPL.Rows.valid_on_cell,
  FPL.Rows.High.sep_rows_at,
  FPL.Rows.High.joint_rows_at,
  FPL.Rows.High.dom_empty,
  FPL.Rows.High.row_count,
  FPL.Rows.High.rowOK_sound,
  FPL.Rows.High.row_at_of_block,
  FPL.Vac.piece_sound,
  FPL.room_at_40,
  FPL.Sit.unified,
  FPL.Sit.low_large,
  FPL.Sit.low_table,
  FPL.Sit.star,
  FPL.Case5.large,
  FPL.Case5.separate,
  FPL.Case5.mixed,
  FPL.Case5.dom,
  FPL.Case5.vac_row,
  FPL.theoremS_strict,
  FPL.theoremS,
  FPL.Rows.High.ok_l0,
  FPL.Rows.High.ok_l1,
  FPL.Rows.High.ok_l2,
  FPL.Rows.High.ok_l3,
  FPL.Rows.High.ok_l4,
  FPL.Rows.High.ok_l5,
  FPL.Rows.High.ok_l6,
  FPL.Rows.High.ok_l7,
  FPL.Rows.High.ok_l8,
  FPL.Rows.High.ok_s0,
  FPL.Rows.High.ok_s1,
  FPL.Rows.High.ok_s2,
  FPL.Rows.High.ok_s3,
  FPL.Rows.High.ok_s4,
  FPL.Rows.High.ok_s5,
  FPL.Rows.High.ok_s6,
  FPL.Rows.High.ok_s9,
  FPL.Rows.High.ok_j0,
  FPL.Rows.High.ok_j1,
  FPL.Rows.High.ok_j2,
  FPL.Rows.High.ok_j3,
  FPL.Rows.High.ok_j4,
  FPL.Rows.High.ok_j5,
  FPL.Rows.High.ok_j6,
  FPL.Rows.High.ok_j7,
  FPL.Rows.High.ok_j8,
  FPL.Rows.High.ok_j9,
  FPL.Rows.High.ok_j10,
  FPL.Rows.High.ok_k0,
  FPL.Rows.High.ok_k1,
  FPL.Rows.High.ok_k2,
  FPL.Bridge.theoremS_ncard,
  FPL.Bridge.theoremS_iff_mathlib,
  FPL.Bridge.cnt_eq_ncard,
  FPL.Bridge.alpha_eq_indepNum,
  FPL.Bridge.cutoff_eq,
  FPL.Bridge.tail_mathlib,
  FPL.Bridge.problem_6_3,
  FPL.cnt_succ_le_of_cutoff_le,
  FPL.unimodal_of_prefix_logConcave,
  FPL.unimodal_of_theoremS,
  FPL.Sparse.s4_n0_spec,
  FPL.Sparse.Small.factor,
  FPL.HardCore.Core.cov_eq_sum,
  FPL.HardCore.Core.heaviest_eq_sum_excess,
  FPL.Sparse.s4_1,
  FPL.Case5.core_inhabited,
  FPL.Case5.below_inhabited,
  FPL.Case5.low_core_inhabited,
  FPL.Case5.sit_exists]

#fpl_road FPL.Bridge.theoremS_strict_ncard

#fpl_avoids FPL.Bridge.theoremS_strict_ncard [FPL.DenseRow, FPL.TailRow, FPL.Rows.diff_pos_of_row_dense, FPL.Rows.Dual.checkK, FPL.Rows.Dual.checkK_sound, FPL.logConcaveUpTo_conv, FPL.StrictLC, FPL.Coin.pointwise_low, FPL.Sparse.rank_le_five, FPL.CensusUpTo18, FPL.theoremS_of_strict, FPL.logConcave_of_mean_kernel, FPL.Rows.s11_2, FPL.Rows.s11_3, FPL.HardCore.s2_1b, FPL.HardCore.s2_1c, FPL.six_le_V, FPL.Case5.below, FPL.Case5.large6, FPL.Case5.small, FPL.Vac.vacancy_dense, FPL.Vac.Gq, FPL.Vac.th_ge, FPL.Vac.aex_ge, FPL.Vac.vacancy_on_interval, FPL.Vac.chain, FPL.Vac.vac_chain, FPL.Vac.slab_vac, FPL.Rows.Wide, FPL.Rows.Window, FPL.Rows.wide_rows_valid, FPL.Rows.wide_rows_cover, FPL.Rows.window_rows_valid, FPL.Rows.window_rows_cover, FPL.Rows.Core.core_rows_at, FPL.Rows.Core.Reg, FPL.Rows.Core.pos_of_valid, FPL.Rows.Core.rowOK_sound, FPL.Rows.Core.row_at_of_block, FPL.Disp.Joint.theta_slab, FPL.Disp.Joint.omega_slab, FPL.Rows.High.row_lemma, FPL.Rows.low_rows_valid, FPL.Rows.low_rows_cover, FPL.Sit.case4_40, FPL.Rows.Low.lowTable, FPL.cnt_eq_sum_choose, FPL.HardCore.root_recursion, FPL.Vac.vacancy_low, FPL.Rows.diff_pos_of_row_low]

#fpl_pin [FPL.TheoremS,
  FPL.Bridge.theoremS_strict_ncard,
  FPL.Bridge.barrier_strict_ncard,
  FPL.rank_below_cutoff,
  FPL.coins_law,
  FPL.cnt_eq_sum_choose,
  FPL.sum_indSets_eq_coins,
  FPL.variance_split,
  FPL.logConcave_of_mean_kernel_pos,
  FPL.mean_kernel_eq,
  FPL.logConcave_of_coins,
  FPL.HardCore.Core.ex_occ,
  FPL.HardCore.rho_r_bounds,
  FPL.HardCore.marginal_eq,
  FPL.HardCore.root_recursion,
  FPL.HardCore.cond_prob_root,
  FPL.HardCore.prob_root_of_subtree,
  FPL.HardCore.exists_rooting,
  FPL.HardCore.exists_activity_mean,
  FPL.HardCore.mean_strictMono,
  FPL.HardCore.mean_le,
  FPL.HardCore.cov_eq_sum_innovations,
  FPL.HardCore.exists_heaviest,
  FPL.HardCore.half_mean_le_heaviest,
  FPL.HardCore.classL_of_heaviest,
  FPL.HardCore.heaviest_eq_sum_excess,
  FPL.telescope,
  FPL.HardCore.two_state,
  FPL.Sparse.slab_inequality,
  FPL.Sparse.logConcave_of_many_vertices,
  FPL.Sparse.n0_values,
  FPL.Sparse.n0_lt,
  FPL.Sparse.dense_of_few_vertices,
  FPL.product_lemma,
  FPL.conv_nonneg,
  FPL.noGaps_conv,
  FPL.Strict.conv,
  FPL.Strict.logConcave,
  FPL.Sparse.LogConcave.mul_closed,
  FPL.Sparse.rank_le_five_strict,
  FPL.Sparse.Census.forest_le_18,
  FPL.Sparse.logConcave_of_small_components,
  FPL.Disp.var_two_le,
  FPL.Disp.var_le_of_potential,
  FPL.Disp.theta_le_low,
  FPL.Width.var_free_le_mean_free,
  FPL.Width.width_of_rooting,
  FPL.Vac.vacancy_exp,
  FPL.Vac.vacancy,
  FPL.Vac.aex_low,
  FPL.Vac.aex_dense,
  FPL.Vac.aex_ge_simple,
  FPL.Vac.th_ge_simple,
  FPL.Vac.hyp_simple,
  FPL.Vac.vacancy_closed,
  FPL.Disp.var_le,
  FPL.quadPrice_add_le,
  FPL.Disp.Mixed.prices_ok,
  FPL.Disp.Joint.prices_ok,
  FPL.Disp.mixed_of_cond,
  FPL.Disp.theta_omega,
  FPL.Disp.joint_fifth,
  FPL.Disp.Joint.Theta1.theta_bound,
  FPL.Disp.Joint.Theta2.theta_bound,
  FPL.Disp.mixed_line,
  FPL.Disp.Mixed.mixed_line,
  FPL.Disp.Mixed.cert_le,
  FPL.Disp.Mixed.cert_low_le,
  FPL.Disp.Mixed.Window.mixed_window,
  FPL.Disp.Mixed.Low.mixed_low,
  FPL.Size.mean_ge_of_potential,
  FPL.Size.SizeOK.of_le,
  FPL.Size.size_formula,
  FPL.Coin.K_identity,
  FPL.Coin.pointwise,
  FPL.Coin.coin_step,
  FPL.Coin.coin_low,
  FPL.Coin.pK_pos_low18,
  FPL.Coin.coin_dense,
  FPL.Coin.pK_pos_dense_one,
  FPL.Rows.row_lemma,
  FPL.Rows.row_on_cell,
  FPL.Rows.mean_pos,
  FPL.Rows.rowCost_convex,
  FPL.Rows.floor_rule,
  FPL.Rows.High.pos_of_valid,
  FPL.Rows.High.low_rows_at,
  FPL.Rows.High.low_count,
  FPL.Rows.High.buffer_of_block,
  FPL.Rows.High.theta_decr,
  FPL.Rows.Low.startOK_sound,
  FPL.Rows.Low.region_far,
  FPL.Rows.Dual.cellsK_sound,
  FPL.Rows.Dual.cellK_sound,
  FPL.Rows.valid_on_cell,
  FPL.Rows.High.sep_rows_at,
  FPL.Rows.High.joint_rows_at,
  FPL.Rows.High.dom_empty,
  FPL.Rows.High.row_count,
  FPL.Rows.High.rowOK_sound,
  FPL.Rows.High.row_at_of_block,
  FPL.Vac.piece_sound,
  FPL.room_at_40,
  FPL.Sit.unified,
  FPL.Sit.low_large,
  FPL.Sit.low_table,
  FPL.Sit.star,
  FPL.Case5.large,
  FPL.Case5.separate,
  FPL.Case5.mixed,
  FPL.Case5.dom,
  FPL.Case5.vac_row,
  FPL.theoremS_strict,
  FPL.theoremS,
  FPL.Rows.High.ok_l0,
  FPL.Rows.High.ok_l1,
  FPL.Rows.High.ok_l2,
  FPL.Rows.High.ok_l3,
  FPL.Rows.High.ok_l4,
  FPL.Rows.High.ok_l5,
  FPL.Rows.High.ok_l6,
  FPL.Rows.High.ok_l7,
  FPL.Rows.High.ok_l8,
  FPL.Rows.High.ok_s0,
  FPL.Rows.High.ok_s1,
  FPL.Rows.High.ok_s2,
  FPL.Rows.High.ok_s3,
  FPL.Rows.High.ok_s4,
  FPL.Rows.High.ok_s5,
  FPL.Rows.High.ok_s6,
  FPL.Rows.High.ok_s9,
  FPL.Rows.High.ok_j0,
  FPL.Rows.High.ok_j1,
  FPL.Rows.High.ok_j2,
  FPL.Rows.High.ok_j3,
  FPL.Rows.High.ok_j4,
  FPL.Rows.High.ok_j5,
  FPL.Rows.High.ok_j6,
  FPL.Rows.High.ok_j7,
  FPL.Rows.High.ok_j8,
  FPL.Rows.High.ok_j9,
  FPL.Rows.High.ok_j10,
  FPL.Rows.High.ok_k0,
  FPL.Rows.High.ok_k1,
  FPL.Rows.High.ok_k2,
  FPL.Bridge.theoremS_ncard,
  FPL.Bridge.theoremS_iff_mathlib,
  FPL.Bridge.cnt_eq_ncard,
  FPL.Bridge.alpha_eq_indepNum,
  FPL.Bridge.cutoff_eq,
  FPL.Bridge.tail_mathlib,
  FPL.Bridge.problem_6_3,
  FPL.cnt_succ_le_of_cutoff_le,
  FPL.unimodal_of_prefix_logConcave,
  FPL.unimodal_of_theoremS,
  FPL.Sparse.s4_n0_spec,
  FPL.Sparse.Small.factor,
  FPL.HardCore.Core.cov_eq_sum,
  FPL.HardCore.Core.heaviest_eq_sum_excess,
  FPL.Sparse.s4_1,
  FPL.Case5.core_inhabited,
  FPL.Case5.below_inhabited,
  FPL.Case5.low_core_inhabited,
  FPL.Case5.sit_exists] shown [FPL.TheoremS,
  FPL.Bridge.theoremS_strict_ncard,
  FPL.Bridge.barrier_strict_ncard,
  FPL.rank_below_cutoff,
  FPL.coins_law,
  FPL.cnt_eq_sum_choose,
  FPL.sum_indSets_eq_coins,
  FPL.variance_split,
  FPL.logConcave_of_mean_kernel_pos,
  FPL.mean_kernel_eq,
  FPL.logConcave_of_coins,
  FPL.HardCore.Core.ex_occ,
  FPL.HardCore.rho_r_bounds,
  FPL.HardCore.marginal_eq,
  FPL.HardCore.root_recursion,
  FPL.HardCore.cond_prob_root,
  FPL.HardCore.prob_root_of_subtree,
  FPL.HardCore.exists_rooting,
  FPL.HardCore.exists_activity_mean,
  FPL.HardCore.mean_strictMono,
  FPL.HardCore.mean_le,
  FPL.HardCore.cov_eq_sum_innovations,
  FPL.HardCore.exists_heaviest,
  FPL.HardCore.half_mean_le_heaviest,
  FPL.HardCore.classL_of_heaviest,
  FPL.HardCore.heaviest_eq_sum_excess,
  FPL.telescope,
  FPL.HardCore.two_state,
  FPL.Sparse.slab_inequality,
  FPL.Sparse.logConcave_of_many_vertices,
  FPL.Sparse.n0_values,
  FPL.Sparse.n0_lt,
  FPL.Sparse.dense_of_few_vertices,
  FPL.product_lemma,
  FPL.conv_nonneg,
  FPL.noGaps_conv,
  FPL.Strict.conv,
  FPL.Strict.logConcave,
  FPL.Sparse.LogConcave.mul_closed,
  FPL.Sparse.rank_le_five_strict,
  FPL.Sparse.Census.forest_le_18,
  FPL.Sparse.logConcave_of_small_components,
  FPL.Disp.var_two_le,
  FPL.Disp.var_le_of_potential,
  FPL.Disp.theta_le_low,
  FPL.Width.var_free_le_mean_free,
  FPL.Width.width_of_rooting,
  FPL.Vac.vacancy_exp,
  FPL.Vac.vacancy,
  FPL.Vac.aex_low,
  FPL.Vac.aex_dense,
  FPL.Vac.aex_ge_simple,
  FPL.Vac.th_ge_simple,
  FPL.Vac.hyp_simple,
  FPL.Vac.vacancy_closed,
  FPL.Disp.var_le,
  FPL.quadPrice_add_le,
  FPL.Disp.Mixed.prices_ok,
  FPL.Disp.Joint.prices_ok,
  FPL.Disp.mixed_of_cond,
  FPL.Disp.theta_omega,
  FPL.Disp.joint_fifth,
  FPL.Disp.Joint.Theta1.theta_bound,
  FPL.Disp.Joint.Theta2.theta_bound,
  FPL.Disp.mixed_line,
  FPL.Disp.Mixed.mixed_line,
  FPL.Disp.Mixed.cert_le,
  FPL.Disp.Mixed.cert_low_le,
  FPL.Disp.Mixed.Window.mixed_window,
  FPL.Disp.Mixed.Low.mixed_low,
  FPL.Size.mean_ge_of_potential,
  FPL.Size.SizeOK.of_le,
  FPL.Size.size_formula,
  FPL.Coin.K_identity,
  FPL.Coin.pointwise,
  FPL.Coin.coin_step,
  FPL.Coin.coin_low,
  FPL.Coin.pK_pos_low18,
  FPL.Coin.coin_dense,
  FPL.Coin.pK_pos_dense_one,
  FPL.Rows.row_lemma,
  FPL.Rows.row_on_cell,
  FPL.Rows.mean_pos,
  FPL.Rows.rowCost_convex,
  FPL.Rows.floor_rule,
  FPL.Rows.High.pos_of_valid,
  FPL.Rows.High.low_rows_at,
  FPL.Rows.High.low_count,
  FPL.Rows.High.buffer_of_block,
  FPL.Rows.High.theta_decr,
  FPL.Rows.Low.startOK_sound,
  FPL.Rows.Low.region_far,
  FPL.Rows.Dual.cellsK_sound,
  FPL.Rows.Dual.cellK_sound,
  FPL.Rows.valid_on_cell,
  FPL.Rows.High.sep_rows_at,
  FPL.Rows.High.joint_rows_at,
  FPL.Rows.High.dom_empty,
  FPL.Rows.High.row_count,
  FPL.Rows.High.rowOK_sound,
  FPL.Rows.High.row_at_of_block,
  FPL.Vac.piece_sound,
  FPL.room_at_40,
  FPL.Sit.unified,
  FPL.Sit.low_large,
  FPL.Sit.low_table,
  FPL.Sit.star,
  FPL.Case5.large,
  FPL.Case5.separate,
  FPL.Case5.mixed,
  FPL.Case5.dom,
  FPL.Case5.vac_row,
  FPL.theoremS_strict,
  FPL.theoremS,
  FPL.Bridge.theoremS_ncard,
  FPL.Bridge.theoremS_iff_mathlib,
  FPL.Bridge.cnt_eq_ncard,
  FPL.Bridge.alpha_eq_indepNum,
  FPL.Bridge.cutoff_eq,
  FPL.Bridge.tail_mathlib,
  FPL.Bridge.problem_6_3,
  FPL.cnt_succ_le_of_cutoff_le,
  FPL.unimodal_of_prefix_logConcave,
  FPL.unimodal_of_theoremS,
  FPL.Sparse.s4_n0_spec,
  FPL.Sparse.Small.factor,
  FPL.HardCore.Core.cov_eq_sum,
  FPL.HardCore.Core.heaviest_eq_sum_excess,
  FPL.Sparse.s4_1]
