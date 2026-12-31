import FPL.Sparse.Census.Items

/-!
# 4.4 (computation): the census, part 11

Pieces of the search over the trees with at most 18 vertices, each a run in the kernel.

S is claimed, not established.
-/

set_option maxRecDepth 100000

namespace FPL.Sparse.Census

/-- 510 search nodes. -/
theorem piece1 : loopN (df chkTree 9) 9 8 2218456251536587719731638173697 1 477 (items.drop 5) = true := by
  decide +kernel

/-- 417 search nodes. -/
theorem piece37 : loopN (df chkTree 12) 10 7 4835998433400652074254337 4295098369 417 (items.drop 65) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece42 : loopN (df chkTree 13) 12 5 36895458510911111169 65537 280 (items.drop 14) = true := by
  decide +kernel

/-- 616 search nodes. -/
theorem piece50 : loopN (df chkTree 14) 14 3 281487861809153 1 1 (items.drop 5) = true := by
  decide +kernel

/-- 399 search nodes. -/
theorem piece69 : loopN (df chkTree 14) 14 3 281487861809153 1 398 (items.drop 84) = true := by
  decide +kernel

/-- 14 search nodes. -/
theorem piece71 : loopN (df chkTree 12) 9 8 9671923076447253754806273 281487861809153 14 (items.drop 468) = true := by
  decide +kernel

/-- 37 search nodes. -/
theorem piece78 : loopN (df chkTree 13) 10 7 2418054559325120975273985 281487861809153 37 (items.drop 445) = true := by
  decide +kernel

/-- 561 search nodes. -/
theorem piece84 : loopN (df chkTree 14) 13 4 562971428519937 65537 3 (items.drop 12) = true := by
  decide +kernel

/-- 647 search nodes. -/
theorem piece97 : loopN (df chkTree 14) 12 5 18448151482953170945 4295098369 7 (items.drop 7) = true := by
  decide +kernel

/-- 456 search nodes. -/
theorem piece127 : loopN (df chkTree 15) 15 2 4295098369 1 1 (items.drop 27) = true := by
  decide +kernel

/-- 454 search nodes. -/
theorem piece129 : loopN (df chkTree 15) 15 2 4295098369 1 1 (items.drop 29) = true := by
  decide +kernel

/-- 448 search nodes. -/
theorem piece135 : loopN (df chkTree 15) 15 2 4295098369 1 1 (items.drop 35) = true := by
  decide +kernel

/-- 578 search nodes. -/
theorem piece141 : loopN (df chkTree 15) 15 2 4295098369 1 4 (items.drop 54) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece154 : loopN (df chkTree 14) 12 5 1125934266908673 4295098369 280 (items.drop 14) = true := by
  decide +kernel

/-- 470 search nodes. -/
theorem piece170 : loopN (df chkTree 15) 14 3 8590131201 65537 1 (items.drop 13) = true := by
  decide +kernel

/-- 650 search nodes. -/
theorem piece173 : loopN (df chkTree 15) 14 3 8590131201 65537 2 (items.drop 16) = true := by
  decide +kernel

/-- 335 search nodes. -/
theorem piece217 : loopN (df chkTree 15) 12 5 18447870003681492993 4295163905 335 (items.drop 147) = true := by
  decide +kernel

/-- 670 search nodes. -/
theorem piece222 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 9) = true := by
  decide +kernel

/-- 560 search nodes. -/
theorem piece226 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 13) = true := by
  decide +kernel

/-- 445 search nodes. -/
theorem piece251 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 38) = true := by
  decide +kernel

/-- 432 search nodes. -/
theorem piece264 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 51) = true := by
  decide +kernel

/-- 429 search nodes. -/
theorem piece267 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 54) = true := by
  decide +kernel

/-- 404 search nodes. -/
theorem piece292 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 79) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece316 : loopN (df chkTree 14) 10 7 73791479967480479745 18447869999386460161 442 (items.drop 3) = true := by
  decide +kernel

/-- 525 search nodes. -/
theorem piece318 : loopN (df chkTree 15) 13 4 17180131329 4295098369 1 (items.drop 4) = true := by
  decide +kernel

/-- 188 search nodes. -/
theorem piece333 : loopN (df chkTree 15) 12 5 562980018520065 8590131201 188 (items.drop 294) = true := by
  decide +kernel

/-- 480 search nodes. -/
theorem piece352 : loopN (df chkTree 16) 15 2 131073 65537 1 (items.drop 13) = true := by
  decide +kernel

/-- 594 search nodes. -/
theorem piece379 : loopN (df chkTree 16) 15 2 131073 65537 4 (items.drop 50) = true := by
  decide +kernel

/-- 616 search nodes. -/
theorem piece393 : loopN (df chkTree 16) 14 3 4295163905 131073 1 (items.drop 5) = true := by
  decide +kernel

/-- 474 search nodes. -/
theorem piece420 : loopN (df chkTree 16) 14 3 4295163905 4295098369 1 (items.drop 9) = true := by
  decide +kernel

/-- 686 search nodes. -/
theorem piece433 : loopN (df chkTree 16) 14 3 4295163905 4295098369 13 (items.drop 36) = true := by
  decide +kernel

/-- 5 search nodes. -/
theorem piece454 : loopN (df chkTree 16) 13 4 12885164033 8590131201 5 (items.drop 477) = true := by
  decide +kernel

/-- 639 search nodes. -/
theorem piece466 : loopN (df chkTree 16) 13 4 281487861874689 281487861809153 6 (items.drop 15) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece476 : loopN (df chkTree 16) 12 5 562975723552769 12885164033 61 (items.drop 11) = true := by
  decide +kernel

/-- 466 search nodes. -/
theorem piece488 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 17) = true := by
  decide +kernel

/-- 462 search nodes. -/
theorem piece492 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 21) = true := by
  decide +kernel

/-- 413 search nodes. -/
theorem piece541 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 70) = true := by
  decide +kernel

/-- 382 search nodes. -/
theorem piece572 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 101) = true := by
  decide +kernel

/-- 367 search nodes. -/
theorem piece587 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 116) = true := by
  decide +kernel

/-- 695 search nodes. -/
theorem piece605 : loopN (df chkTree 17) 17 0 1 1 2 (items.drop 135) = true := by
  decide +kernel

/-- 667 search nodes. -/
theorem piece612 : loopN (df chkTree 17) 17 0 1 1 2 (items.drop 149) = true := by
  decide +kernel

end FPL.Sparse.Census
