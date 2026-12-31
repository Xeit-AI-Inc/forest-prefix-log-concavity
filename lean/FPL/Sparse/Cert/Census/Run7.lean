import FPL.Sparse.Census.Items

/-!
# 4.4 (computation): the census, part 7

Pieces of the search over the trees with at most 18 vertices, each a run in the kernel.

S is claimed, not established.
-/

set_option maxRecDepth 100000

namespace FPL.Sparse.Census

/-- 700 search nodes. -/
theorem piece22 : loopN (df chkTree 12) 10 7 79236625345497095829247688705 131073 348 (items.drop 2) = true := by
  decide +kernel

/-- 525 search nodes. -/
theorem piece26 : loopN (df chkTree 13) 13 4 18447869999386460161 1 1 (items.drop 4) = true := by
  decide +kernel

/-- 469 search nodes. -/
theorem piece59 : loopN (df chkTree 14) 14 3 281487861809153 1 1 (items.drop 14) = true := by
  decide +kernel

/-- 188 search nodes. -/
theorem piece94 : loopN (df chkTree 14) 12 5 18448151482953170945 131073 188 (items.drop 294) = true := by
  decide +kernel

/-- 239 search nodes. -/
theorem piece103 : loopN (df chkTree 14) 11 6 55343047022435762177 8590131201 239 (items.drop 243) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece104 : loopN (df chkTree 14) 11 6 1209018056431274006282241 4295163905 318 (items.drop 6) = true := by
  decide +kernel

/-- 610 search nodes. -/
theorem piece139 : loopN (df chkTree 15) 15 2 4295098369 1 4 (items.drop 46) = true := by
  decide +kernel

/-- 630 search nodes. -/
theorem piece147 : loopN (df chkTree 15) 15 2 4295098369 1 399 (items.drop 83) = true := by
  decide +kernel

/-- 570 search nodes. -/
theorem piece202 : loopN (df chkTree 15) 13 4 281492156841985 4295098369 3 (items.drop 9) = true := by
  decide +kernel

/-- 670 search nodes. -/
theorem piece212 : loopN (df chkTree 15) 12 5 844454995230721 8590131201 4 (items.drop 5) = true := by
  decide +kernel

/-- 564 search nodes. -/
theorem piece214 : loopN (df chkTree 15) 12 5 844454995230721 8590131201 459 (items.drop 23) = true := by
  decide +kernel

/-- 511 search nodes. -/
theorem piece228 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 15) = true := by
  decide +kernel

/-- 460 search nodes. -/
theorem piece236 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 23) = true := by
  decide +kernel

/-- 457 search nodes. -/
theorem piece239 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 26) = true := by
  decide +kernel

/-- 453 search nodes. -/
theorem piece243 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 30) = true := by
  decide +kernel

/-- 449 search nodes. -/
theorem piece247 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 34) = true := by
  decide +kernel

/-- 402 search nodes. -/
theorem piece294 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 81) = true := by
  decide +kernel

/-- 400 search nodes. -/
theorem piece296 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 83) = true := by
  decide +kernel

/-- 668 search nodes. -/
theorem piece302 : loopN (df chkTree 16) 16 1 65537 1 8 (items.drop 113) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece307 : loopN (df chkTree 16) 16 1 65537 1 235 (items.drop 169) = true := by
  decide +kernel

/-- 600 search nodes. -/
theorem piece328 : loopN (df chkTree 15) 12 5 562980018520065 8590131201 1 (items.drop 2) = true := by
  decide +kernel

/-- 647 search nodes. -/
theorem piece331 : loopN (df chkTree 15) 12 5 562980018520065 8590131201 7 (items.drop 7) = true := by
  decide +kernel

/-- 486 search nodes. -/
theorem piece351 : loopN (df chkTree 16) 15 2 131073 65537 1 (items.drop 12) = true := by
  decide +kernel

/-- 465 search nodes. -/
theorem piece357 : loopN (df chkTree 16) 15 2 131073 65537 1 (items.drop 18) = true := by
  decide +kernel

/-- 626 search nodes. -/
theorem piece377 : loopN (df chkTree 16) 15 2 131073 65537 4 (items.drop 42) = true := by
  decide +kernel

/-- 158 search nodes. -/
theorem piece389 : loopN (df chkTree 15) 11 6 18448432970814849025 17180131329 158 (items.drop 324) = true := by
  decide +kernel

/-- 473 search nodes. -/
theorem piece398 : loopN (df chkTree 16) 14 3 4295163905 131073 1 (items.drop 10) = true := by
  decide +kernel

/-- 650 search nodes. -/
theorem piece404 : loopN (df chkTree 16) 14 3 4295163905 131073 2 (items.drop 16) = true := by
  decide +kernel

/-- 698 search nodes. -/
theorem piece407 : loopN (df chkTree 16) 14 3 4295163905 131073 4 (items.drop 24) = true := by
  decide +kernel

/-- 561 search nodes. -/
theorem piece441 : loopN (df chkTree 16) 13 4 12885164033 4295163905 3 (items.drop 12) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece444 : loopN (df chkTree 16) 13 4 12885164033 4295163905 445 (items.drop 32) = true := by
  decide +kernel

/-- 443 search nodes. -/
theorem piece511 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 40) = true := by
  decide +kernel

/-- 434 search nodes. -/
theorem piece520 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 49) = true := by
  decide +kernel

/-- 427 search nodes. -/
theorem piece527 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 56) = true := by
  decide +kernel

/-- 418 search nodes. -/
theorem piece536 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 65) = true := by
  decide +kernel

/-- 415 search nodes. -/
theorem piece539 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 68) = true := by
  decide +kernel

/-- 377 search nodes. -/
theorem piece577 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 106) = true := by
  decide +kernel

/-- 372 search nodes. -/
theorem piece582 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 111) = true := by
  decide +kernel

/-- 683 search nodes. -/
theorem piece608 : loopN (df chkTree 17) 17 0 1 1 2 (items.drop 141) = true := by
  decide +kernel

end FPL.Sparse.Census
