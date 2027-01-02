import ReaderInstalledMiddle2752
import ReaderInstalledOrdinary2752
import ReaderInstalledSelectedSlot2752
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

/-- A supplied installed menu uses the cache selector on each unary ring request. -/
theorem Supplier.Supplied.menu_selU {c : Supplier.Cache} {profile : P → Fin 3}
    {cap : ℕ → ℕ} {hide : Supplier.Hide} {d : Menu Supplier.Var}
    (sp : Supplier.Supplied c profile cap hide d) (h : Hash) (r : Ring)
    (unary : (d.M h).kind r = .unary) :
    (d.M h).selU r = c.selected (Physical.nextSlot r) := by
  have same : d.M h = middle h (c.examined.data c.active) := by
    simp only [Menu.M, sp.visits, sp.active]
  rw [same] at unary ⊢
  exact c.middle_selU c.active h r unary

#print axioms Supplier.Cache.middle_selU
#print axioms Supplier.Supplied.menu_selU
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
