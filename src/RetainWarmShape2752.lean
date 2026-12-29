import WarmSlot2752

namespace RetainWarmLink2752
open WarmMenuFields2752 (widths top levels fields atDepth)
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem front_depth {s : Nat} (hs : s < 4) (far : Bool) (v j : Nat) :
    atDepth s far v j = atDepth 0 far v j := by
  have h : s < 10 := by omega
  have t : ¬32 < s+25 := by omega
  simp only [atDepth, widths, top, hs, h, t, false_and, if_true, if_false,
    show 0 < 4 by decide, show 0 < 10 by decide, show ¬32 < 0+25 by decide]

theorem early_depth {s : Nat} (lo : 4 ≤ s) (hi : s < 8) (v j : Nat) :
    atDepth s false v j = atDepth 4 false v j := by
  have h : s < 10 := by omega
  have t : ¬32 < s+25 := by omega
  have a : ¬s < 4 := by omega
  have u : min (44-(s+25)) (if v = ((512 : Nat) >>> j) - (1 <<< (9-8)) then 9 else 10) =
      (if v = ((512 : Nat) >>> j) - (1 <<< (9-8)) then 9 else 10) := by
    split <;> omega
  have w : min (44-(4+25)) (if v = ((512 : Nat) >>> j) - (1 <<< (9-8)) then 9 else 10) =
      (if v = ((512 : Nat) >>> j) - (1 <<< (9-8)) then 9 else 10) := by
    split <;> omega
  simp only [atDepth, widths, top, a, h, t, false_and, if_true, if_false,
    show ¬4 < 4 by decide, show 4 < 10 by decide, show ¬32 < 4+25 by decide, u, w]

theorem front_menu {s : Nat} (hs : s < 4) (far : Bool) (p : Nat → Nat) :
    WarmSlot2752.menu s far p = WarmSlot2752.menu 0 far p := by
  have h : s < 10 := by omega
  simp only [WarmSlot2752.menu, levels, hs, if_true, show 0 < 4 by decide]
  apply congrArg (fun f => List.map f [254,126,62,30,14,6,2])
  funext v
  simp only [WarmSlot2752.field, fields, top, h, show 0 < 10 by decide,
    if_true, front_depth hs]

theorem early_menu {s : Nat} (lo : 4 ≤ s) (hi : s < 8) (p : Nat → Nat) :
    WarmSlot2752.menu s false p = WarmSlot2752.menu 4 false p := by
  have h : s < 10 := by omega
  have a : ¬s < 4 := by omega
  simp only [WarmSlot2752.menu, levels, a, h, if_false, if_true, show ¬4 < 4 by decide,
    show 4 < 10 by decide]
  apply congrArg (fun f => List.map f [510,254,126,62,30,14,6,2])
  funext v
  simp only [WarmSlot2752.field, fields, top, h, show 4 < 10 by decide,
    if_true, early_depth lo hi]

end RetainWarmLink2752
