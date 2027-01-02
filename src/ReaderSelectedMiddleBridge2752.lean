import ReaderInstalledMiddle2752
import ReaderInstalledOrdinary2752
import ReaderInstalledHideSalt2752
import ReaderPhysicalSupplier2752
import Uniform2752NonceOrderedRequests

/-! The installed unary selector is the selected source at the next physical slot. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2754.Calls.Wire (Ring)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
  (Block Ordered Snapshot Vectors)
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

/-- At a covered owner, the selected unary source is structural even when its label changes. -/
theorem _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.selected_eq_at_covered
    {p : P} (R R' : Ordered.Table) (L L' : Vectors)
    (one one' : Physical.Slot → Lab → BitVec 256)
    (two two' : Physical.Slot → Physical.Slot → Lab → Lab → BitVec 256)
    (a b : Snapshot p) (yesA : R p = some a) (yesB : R' p = some b)
    (coveredA : a.Covered) (coveredB : b.Covered)
    (activeA : (Ordered.cache R L one two).active p)
    (activeB : (Ordered.cache R' L' one' two').active p)
    (s : Physical.Slot) (pos : s.p = Uniform2754.Calls.Wire.widen (Physical.packed p))
    {c : Block.Column p} (dec : Block.decode p s = some c) :
    (Ordered.cache R L one two).selected s =
      (Ordered.cache R' L' one' two').selected s := by
  have variable : Supplier.VariableSlot s := by
    by_contra no
    rw [Block.decode, if_neg no] at dec
    contradiction
  have validA : (Ordered.cache R L one two).valid s :=
    ⟨⟨p, pos, activeA⟩, Ordered.chosenMem L yesA coveredA pos dec⟩
  have validB : (Ordered.cache R' L' one' two').valid s :=
    ⟨⟨p, pos, activeB⟩, Ordered.chosenMem L' yesB coveredB pos dec⟩
  exact Supplier.Cache.selected_eq_of_valid _ _ s variable validA validB

#print axioms Supplier.Cache.middle_selU
#print axioms Supplier.Supplied.menu_selU
#print axioms _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.selected_eq_at_covered
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
