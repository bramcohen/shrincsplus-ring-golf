import ReaderInstalledMiddle2752
import ReaderPhysicalSupplier2752

/-! The installed unary selector is the selected source at the next physical slot. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2754.Calls.Wire (Ring)
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem Supplier.Cache.middle_selU (c : Supplier.Cache) (active : P → Prop)
    (h : Hash) (r : Ring)
    (unary : (middle h (c.examined.data active)).kind r = .unary) :
    (middle h (c.examined.data active)).selU r =
      c.selected (Physical.nextSlot r) := by
  change (if Physical.kind active r = .unary then
      c.selected (Physical.nextSlot r) else none) = c.selected (Physical.nextSlot r)
  exact if_pos unary

#print axioms Supplier.Cache.middle_selU
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
