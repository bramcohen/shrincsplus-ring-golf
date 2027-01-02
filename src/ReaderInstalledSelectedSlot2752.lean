import ReaderInstalledHideSalt2752
import Uniform2752NonceOrderedRequests

/-! The selected unary source survives a change of the current ordered
assignment when both owner snapshots cover the same structural slot. -/

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2754.Calls.Wire (widen)
open Physical (Slot packed)
open Installed.Supplier (Cache VariableSlot)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem selected_eq_at_covered
    {p : P} {R S : Table} {L M : Vectors}
    {one one' : Slot → Lab → BitVec 256}
    {two two' : Slot → Slot → Lab → Lab → BitVec 256}
    {a b : Snapshot p} {s : Slot} {c : Block.Column p}
    (activeA : (cache R L one two).active p)
    (activeB : (cache S M one' two').active p)
    (yesA : R p = some a) (yesB : S p = some b)
    (coveredA : a.Covered) (coveredB : b.Covered)
    (pos : s.p = widen (packed p)) (dec : Block.decode p s = some c) :
    (cache R L one two).selected s = (cache S M one' two').selected s := by
  have slot : VariableSlot s := by
    by_contra no
    rw [Block.decode, if_neg no] at dec
    contradiction
  have va : (cache R L one two).valid s :=
    ⟨⟨p, pos, activeA⟩, chosenMem L yesA coveredA pos dec⟩
  have vb : (cache S M one' two').valid s :=
    ⟨⟨p, pos, activeB⟩, chosenMem M yesB coveredB pos dec⟩
  exact Cache.selected_eq_of_valid _ _ s slot va vb

#print axioms selected_eq_at_covered
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered
