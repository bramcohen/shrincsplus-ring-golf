import Uniform2752LargeFirstFilledHistory

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Contacts Paths
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

abbrev Moves (t : Timeline) (c : Change) := Fills t c × Shuffle t c

def move (p : Tariff) (k : Fin 3) (t : Timeline) (w : Path) (c : Change)
    (u : Moves t c) : Equiv.Perm (p.History k t c) :=
  let f := p.fill k t w c u.1
  let h := p.fill_twice k t w c u.1
  let e : Equiv.Perm (p.History k t c) := ⟨f,f,h,h⟩
  (e.trans (p.orderEquiv k t c u.2.1)).trans (p.padEquiv k t c u.2.2)

theorem move_mask (p : Tariff) (k : Fin 3) (t : Timeline) (w : Path) (c : Change)
    (u : Moves t c) (x : p.History k t c) :
    p.historyMask k t w c (p.move k t w c u x) = p.historyMask k t w c x :=
  (p.historyMask_shuffle k t w c u.2 (p.fill k t w c u.1 x)).trans
    (p.mask_fill k t w c u.1 x)

theorem move_cost (p : Tariff) (k : Fin 3) (q j : ℕ) (t : Timeline) (n : ℕ) (w : Path)
    (c : Change) (u : Moves t c) (x : p.History k t c) :
    p.shiftCost k q j t n w c (p.move k t w c u x) = p.shiftCost k q j t n w c x := by
  change p.shiftCost k q j t n w c
    (p.padHistory k t c u.2.2 (p.reorder k t c u.2.1 (p.fill k t w c u.1 x))) = _
  rw [pad_cost,reorder_cost,fill_cost]

#print axioms move_mask
#print axioms move_cost
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
