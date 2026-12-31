import FPL.Sparse.Census.Items

/-!
# 4.4 (computation): the census, part 13

Pieces of the search over the trees with at most 18 vertices, each a run in the kernel.

S is claimed, not established.
-/

set_option maxRecDepth 100000

namespace FPL.Sparse.Census

/-- 689 search nodes. -/
theorem piece0 : loopN (df chkTree 9) 9 8 2218456251536587719731638173697 1 5 (items.drop 0) = true := by
  decide +kernel

/-- 475 search nodes. -/
theorem piece53 : loopN (df chkTree 14) 14 3 281487861809153 1 1 (items.drop 8) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece68 : loopN (df chkTree 14) 14 3 281487861809153 1 35 (items.drop 49) = true := by
  decide +kernel

/-- 561 search nodes. -/
theorem piece95 : loopN (df chkTree 14) 12 5 18448151482953170945 4295098369 1 (items.drop 3) = true := by
  decide +kernel

/-- 510 search nodes. -/
theorem piece109 : loopN (df chkTree 15) 15 2 4295098369 1 1 (items.drop 9) = true := by
  decide +kernel

/-- 625 search nodes. -/
theorem piece145 : loopN (df chkTree 15) 15 2 4295098369 1 5 (items.drop 73) = true := by
  decide +kernel

/-- 559 search nodes. -/
theorem piece160 : loopN (df chkTree 14) 11 6 36896021473749499905 281487861809153 469 (items.drop 13) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece180 : loopN (df chkTree 15) 14 3 8590131201 65537 35 (items.drop 49) = true := by
  decide +kernel

/-- 399 search nodes. -/
theorem piece181 : loopN (df chkTree 15) 14 3 8590131201 65537 398 (items.drop 84) = true := by
  decide +kernel

/-- 37 search nodes. -/
theorem piece185 : loopN (df chkTree 14) 10 7 1209054951608292760551425 562971428519937 37 (items.drop 445) = true := by
  decide +kernel

/-- 678 search nodes. -/
theorem piece189 : loopN (df chkTree 15) 13 4 281492156841985 131073 2 (items.drop 7) = true := by
  decide +kernel

/-- 586 search nodes. -/
theorem piece225 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 12) = true := by
  decide +kernel

/-- 458 search nodes. -/
theorem piece238 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 25) = true := by
  decide +kernel

/-- 452 search nodes. -/
theorem piece244 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 31) = true := by
  decide +kernel

/-- 450 search nodes. -/
theorem piece246 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 33) = true := by
  decide +kernel

/-- 405 search nodes. -/
theorem piece291 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 78) = true := by
  decide +kernel

/-- 686 search nodes. -/
theorem piece300 : loopN (df chkTree 16) 16 1 65537 1 7 (items.drop 99) = true := by
  decide +kernel

/-- 14 search nodes. -/
theorem piece310 : loopN (df chkTree 13) 9 8 295156912481687306241 18447869999386460161 14 (items.drop 468) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece332 : loopN (df chkTree 15) 12 5 562980018520065 8590131201 280 (items.drop 14) = true := by
  decide +kernel

/-- 647 search nodes. -/
theorem piece336 : loopN (df chkTree 15) 12 5 562980018520065 281487861809153 7 (items.drop 7) = true := by
  decide +kernel

/-- 188 search nodes. -/
theorem piece338 : loopN (df chkTree 15) 12 5 562980018520065 281487861809153 188 (items.drop 294) = true := by
  decide +kernel

/-- 471 search nodes. -/
theorem piece354 : loopN (df chkTree 16) 15 2 131073 65537 1 (items.drop 15) = true := by
  decide +kernel

/-- 462 search nodes. -/
theorem piece360 : loopN (df chkTree 16) 15 2 131073 65537 1 (items.drop 21) = true := by
  decide +kernel

/-- 630 search nodes. -/
theorem piece386 : loopN (df chkTree 16) 15 2 131073 65537 399 (items.drop 83) = true := by
  decide +kernel

/-- 475 search nodes. -/
theorem piece396 : loopN (df chkTree 16) 14 3 4295163905 131073 1 (items.drop 8) = true := by
  decide +kernel

/-- 650 search nodes. -/
theorem piece415 : loopN (df chkTree 16) 14 3 4295163905 4295098369 1 (items.drop 4) = true := by
  decide +kernel

/-- 468 search nodes. -/
theorem piece426 : loopN (df chkTree 16) 14 3 4295163905 4295098369 1 (items.drop 15) = true := by
  decide +kernel

/-- 666 search nodes. -/
theorem piece432 : loopN (df chkTree 16) 14 3 4295163905 4295098369 4 (items.drop 32) = true := by
  decide +kernel

/-- 525 search nodes. -/
theorem piece436 : loopN (df chkTree 16) 13 4 12885164033 4295163905 1 (items.drop 4) = true := by
  decide +kernel

/-- 5 search nodes. -/
theorem piece462 : loopN (df chkTree 16) 13 4 281487861874689 4295163905 5 (items.drop 477) = true := by
  decide +kernel

/-- 335 search nodes. -/
theorem piece479 : loopN (df chkTree 16) 12 5 562975723552769 281487861874689 335 (items.drop 147) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece480 : loopN (df chkTree 16) 12 5 562975723552769 281492156841985 208 (items.drop 13) = true := by
  decide +kernel

/-- 441 search nodes. -/
theorem piece513 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 42) = true := by
  decide +kernel

/-- 436 search nodes. -/
theorem piece518 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 47) = true := by
  decide +kernel

/-- 425 search nodes. -/
theorem piece529 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 58) = true := by
  decide +kernel

/-- 420 search nodes. -/
theorem piece534 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 63) = true := by
  decide +kernel

/-- 412 search nodes. -/
theorem piece542 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 71) = true := by
  decide +kernel

/-- 381 search nodes. -/
theorem piece573 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 102) = true := by
  decide +kernel

/-- 368 search nodes. -/
theorem piece586 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 115) = true := by
  decide +kernel

/-- 615 search nodes. -/
theorem piece625 : loopN (df chkTree 17) 17 0 1 1 2 (items.drop 175) = true := by
  decide +kernel

/-- 587 search nodes. -/
theorem piece632 : loopN (df chkTree 17) 17 0 1 1 2 (items.drop 189) = true := by
  decide +kernel

end FPL.Sparse.Census
