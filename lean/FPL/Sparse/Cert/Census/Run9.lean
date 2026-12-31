import FPL.Sparse.Census.Items

/-!
# 4.4 (computation): the census, part 9

Pieces of the search over the trees with at most 18 vertices, each a run in the kernel.

S is claimed, not established.
-/

set_option maxRecDepth 100000

namespace FPL.Sparse.Census

/-- 700 search nodes. -/
theorem piece34 : loopN (df chkTree 13) 13 4 18447869999386460161 1 445 (items.drop 32) = true := by
  decide +kernel

/-- 561 search nodes. -/
theorem piece39 : loopN (df chkTree 13) 12 5 36895458510911111169 65537 1 (items.drop 3) = true := by
  decide +kernel

/-- 647 search nodes. -/
theorem piece41 : loopN (df chkTree 13) 12 5 36895458510911111169 65537 7 (items.drop 7) = true := by
  decide +kernel

/-- 683 search nodes. -/
theorem piece47 : loopN (df chkTree 13) 11 6 1209036503738301964222465 4295098369 10 (items.drop 3) = true := by
  decide +kernel

/-- 600 search nodes. -/
theorem piece89 : loopN (df chkTree 14) 12 5 18448151482953170945 131073 1 (items.drop 2) = true := by
  decide +kernel

/-- 188 search nodes. -/
theorem piece99 : loopN (df chkTree 14) 12 5 18448151482953170945 4295098369 188 (items.drop 294) = true := by
  decide +kernel

/-- 520 search nodes. -/
theorem piece108 : loopN (df chkTree 15) 15 2 4295098369 1 1 (items.drop 8) = true := by
  decide +kernel

/-- 464 search nodes. -/
theorem piece119 : loopN (df chkTree 15) 15 2 4295098369 1 1 (items.drop 19) = true := by
  decide +kernel

/-- 461 search nodes. -/
theorem piece122 : loopN (df chkTree 15) 15 2 4295098369 1 1 (items.drop 22) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece142 : loopN (df chkTree 15) 15 2 4295098369 1 5 (items.drop 58) = true := by
  decide +kernel

/-- 650 search nodes. -/
theorem piece144 : loopN (df chkTree 15) 15 2 4295098369 1 5 (items.drop 68) = true := by
  decide +kernel

/-- 511 search nodes. -/
theorem piece187 : loopN (df chkTree 15) 13 4 281492156841985 131073 1 (items.drop 5) = true := by
  decide +kernel

/-- 604 search nodes. -/
theorem piece208 : loopN (df chkTree 15) 12 5 844454995230721 4295163905 3 (items.drop 4) = true := by
  decide +kernel

/-- 697 search nodes. -/
theorem piece215 : loopN (df chkTree 15) 12 5 18447870003681492993 4295163905 6 (items.drop 6) = true := by
  decide +kernel

/-- 488 search nodes. -/
theorem piece229 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 16) = true := by
  decide +kernel

/-- 403 search nodes. -/
theorem piece293 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 80) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece312 : loopN (df chkTree 14) 11 6 2251851353686017 281487861809153 318 (items.drop 6) = true := by
  decide +kernel

/-- 239 search nodes. -/
theorem piece342 : loopN (df chkTree 15) 11 6 1688897105297409 562971428519937 239 (items.drop 243) = true := by
  decide +kernel

/-- 621 search nodes. -/
theorem piece387 : loopN (df chkTree 15) 11 6 18448432970814849025 17180131329 4 (items.drop 2) = true := by
  decide +kernel

/-- 469 search nodes. -/
theorem piece402 : loopN (df chkTree 16) 14 3 4295163905 131073 1 (items.drop 14) = true := by
  decide +kernel

/-- 473 search nodes. -/
theorem piece421 : loopN (df chkTree 16) 14 3 4295163905 4295098369 1 (items.drop 10) = true := by
  decide +kernel

/-- 639 search nodes. -/
theorem piece451 : loopN (df chkTree 16) 13 4 12885164033 8590131201 6 (items.drop 15) = true := by
  decide +kernel

/-- 660 search nodes. -/
theorem piece452 : loopN (df chkTree 16) 13 4 12885164033 8590131201 11 (items.drop 21) = true := by
  decide +kernel

/-- 678 search nodes. -/
theorem piece456 : loopN (df chkTree 16) 13 4 281487861874689 4295163905 2 (items.drop 7) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece461 : loopN (df chkTree 16) 13 4 281487861874689 4295163905 445 (items.drop 32) = true := by
  decide +kernel

/-- 561 search nodes. -/
theorem piece465 : loopN (df chkTree 16) 13 4 281487861874689 281487861809153 3 (items.drop 12) = true := by
  decide +kernel

/-- 457 search nodes. -/
theorem piece497 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 26) = true := by
  decide +kernel

/-- 453 search nodes. -/
theorem piece501 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 30) = true := by
  decide +kernel

/-- 449 search nodes. -/
theorem piece505 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 34) = true := by
  decide +kernel

/-- 442 search nodes. -/
theorem piece512 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 41) = true := by
  decide +kernel

/-- 435 search nodes. -/
theorem piece519 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 48) = true := by
  decide +kernel

/-- 426 search nodes. -/
theorem piece528 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 57) = true := by
  decide +kernel

/-- 419 search nodes. -/
theorem piece535 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 64) = true := by
  decide +kernel

/-- 414 search nodes. -/
theorem piece540 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 69) = true := by
  decide +kernel

/-- 400 search nodes. -/
theorem piece554 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 83) = true := by
  decide +kernel

/-- 376 search nodes. -/
theorem piece578 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 107) = true := by
  decide +kernel

/-- 373 search nodes. -/
theorem piece581 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 110) = true := by
  decide +kernel

/-- 579 search nodes. -/
theorem piece634 : loopN (df chkTree 17) 17 0 1 1 2 (items.drop 193) = true := by
  decide +kernel

/-- 154 search nodes. -/
theorem piece637 : loopN (df chkTree 17) 17 0 1 1 154 (items.drop 328) = true := by
  decide +kernel

end FPL.Sparse.Census
