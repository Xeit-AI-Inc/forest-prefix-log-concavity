import FPL.Sparse.Census.Items

/-!
# 4.4 (computation): the census, part 0

Pieces of the search over the trees with at most 18 vertices, each a run in the kernel.

S is claimed, not established.
-/

set_option maxRecDepth 100000

namespace FPL.Sparse.Census

/-- 700 search nodes. -/
theorem piece2 : loopN (df chkTree 10) 10 7 554622525687708164661690433537 1 64 (items.drop 1) = true := by
  decide +kernel

/-- 621 search nodes. -/
theorem piece19 : loopN (df chkTree 12) 11 6 2418017664429581492682753 65537 4 (items.drop 2) = true := by
  decide +kernel

/-- 559 search nodes. -/
theorem piece48 : loopN (df chkTree 13) 11 6 1209036503738301964222465 4295098369 469 (items.drop 13) = true := by
  decide +kernel

/-- 474 search nodes. -/
theorem piece54 : loopN (df chkTree 14) 14 3 281487861809153 1 1 (items.drop 9) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece75 : loopN (df chkTree 13) 10 7 2418054559325120975273985 8590131201 348 (items.drop 2) = true := by
  decide +kernel

/-- 561 search nodes. -/
theorem piece90 : loopN (df chkTree 14) 12 5 18448151482953170945 131073 1 (items.drop 3) = true := by
  decide +kernel

/-- 600 search nodes. -/
theorem piece146 : loopN (df chkTree 15) 15 2 4295098369 1 5 (items.drop 78) = true := by
  decide +kernel

/-- 475 search nodes. -/
theorem piece165 : loopN (df chkTree 15) 14 3 8590131201 65537 1 (items.drop 8) = true := by
  decide +kernel

/-- 471 search nodes. -/
theorem piece169 : loopN (df chkTree 15) 14 3 8590131201 65537 1 (items.drop 12) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece194 : loopN (df chkTree 15) 13 4 281492156841985 131073 445 (items.drop 32) = true := by
  decide +kernel

/-- 525 search nodes. -/
theorem piece198 : loopN (df chkTree 15) 13 4 281492156841985 4295098369 1 (items.drop 4) = true := by
  decide +kernel

/-- 647 search nodes. -/
theorem piece209 : loopN (df chkTree 15) 12 5 844454995230721 4295163905 7 (items.drop 7) = true := by
  decide +kernel

/-- 188 search nodes. -/
theorem piece220 : loopN (df chkTree 15) 12 5 18447870003681492993 281487861809153 188 (items.drop 294) = true := by
  decide +kernel

/-- 406 search nodes. -/
theorem piece290 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 77) = true := by
  decide +kernel

/-- 637 search nodes. -/
theorem piece301 : loopN (df chkTree 16) 16 1 65537 1 7 (items.drop 106) = true := by
  decide +kernel

/-- 680 search nodes. -/
theorem piece306 : loopN (df chkTree 16) 16 1 65537 1 17 (items.drop 152) = true := by
  decide +kernel

/-- 78 search nodes. -/
theorem piece308 : loopN (df chkTree 16) 16 1 65537 1 78 (items.drop 404) = true := by
  decide +kernel

/-- 660 search nodes. -/
theorem piece325 : loopN (df chkTree 15) 13 4 17180131329 4295098369 11 (items.drop 21) = true := by
  decide +kernel

/-- 321 search nodes. -/
theorem piece340 : loopN (df chkTree 15) 11 6 1688897105297409 281492156841985 321 (items.drop 161) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece341 : loopN (df chkTree 15) 11 6 1688897105297409 562971428519937 238 (items.drop 5) = true := by
  decide +kernel

/-- 458 search nodes. -/
theorem piece364 : loopN (df chkTree 16) 15 2 131073 65537 1 (items.drop 25) = true := by
  decide +kernel

/-- 578 search nodes. -/
theorem piece380 : loopN (df chkTree 16) 15 2 131073 65537 4 (items.drop 54) = true := by
  decide +kernel

/-- 468 search nodes. -/
theorem piece403 : loopN (df chkTree 16) 14 3 4295163905 131073 1 (items.drop 15) = true := by
  decide +kernel

/-- 399 search nodes. -/
theorem piece435 : loopN (df chkTree 16) 14 3 4295163905 4295098369 398 (items.drop 84) = true := by
  decide +kernel

/-- 678 search nodes. -/
theorem piece439 : loopN (df chkTree 16) 13 4 12885164033 4295163905 2 (items.drop 7) = true := by
  decide +kernel

/-- 511 search nodes. -/
theorem piece446 : loopN (df chkTree 16) 13 4 12885164033 8590131201 1 (items.drop 5) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece486 : loopN (df chkTree 16) 12 5 18447869999386525697 18447869999386460161 421 (items.drop 16) = true := by
  decide +kernel

/-- 463 search nodes. -/
theorem piece491 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 20) = true := by
  decide +kernel

/-- 452 search nodes. -/
theorem piece502 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 31) = true := by
  decide +kernel

/-- 450 search nodes. -/
theorem piece504 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 33) = true := by
  decide +kernel

/-- 440 search nodes. -/
theorem piece514 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 43) = true := by
  decide +kernel

/-- 437 search nodes. -/
theorem piece517 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 46) = true := by
  decide +kernel

/-- 424 search nodes. -/
theorem piece530 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 59) = true := by
  decide +kernel

/-- 421 search nodes. -/
theorem piece533 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 62) = true := by
  decide +kernel

/-- 411 search nodes. -/
theorem piece543 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 72) = true := by
  decide +kernel

/-- 379 search nodes. -/
theorem piece575 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 104) = true := by
  decide +kernel

/-- 370 search nodes. -/
theorem piece584 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 113) = true := by
  decide +kernel

/-- 651 search nodes. -/
theorem piece616 : loopN (df chkTree 17) 17 0 1 1 2 (items.drop 157) = true := by
  decide +kernel

/-- 607 search nodes. -/
theorem piece627 : loopN (df chkTree 17) 17 0 1 1 2 (items.drop 179) = true := by
  decide +kernel

end FPL.Sparse.Census
