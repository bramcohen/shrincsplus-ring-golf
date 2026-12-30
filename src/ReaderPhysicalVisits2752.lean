import ReaderPhysicalLocal2752
import ReaderMeasureFamilies2752

/-! ReaderPhysicalSupplier2752.md, use one cache for both physical interfaces. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.Supplier
open ShrincsGolf
open _root_.Alias29.Shortage (Ans)
open _root_.Alias29.U2752.SignerLog (sub)
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2754.Compiler.Tape.ReaderService (Entry)
open Uniform2752.Reader.Prep.Measure (Visits)
noncomputable section
set_option autoImplicit false

structure OtherVisits where
  quarters : QData
  recorded : RData
  keep : Query → Prop
  fixed : Query → Prop
  reply : Query → Ans
  operand : Query → Lab
  releases : List (Entry sub.sizes) → Loc → Bool
  hide : List (Entry sub.sizes) → Physical.Slot → Prop
  available : List (Entry sub.sizes) → Query → Bool

def Cache.visits (c : Cache) (o : OtherVisits) : Visits Var where
  active := c.active
  middle := c.examined
  quarters := o.quarters
  recorded := o.recorded
  keep := o.keep
  fixed := o.fixed
  reply := o.reply
  operand := o.operand
  releases := o.releases
  hidden es j := match j with
    | none => False
    | some s => c.valid s.val ∧ o.hide es s.val
  available := o.available

theorem Supplied.sameVisits {c : Cache} {k : P → Fin 3} {A : ℕ → ℕ}
    {h : Hide} {d : Menu Var} (a : Supplied c k A h d) (o : OtherVisits) :
    (c.visits o).active = d.active ∧ (c.visits o).middle = d.visits :=
  ⟨a.active.symm,a.visits.symm⟩

#print axioms Cache.visits
#print axioms Supplied.sameVisits
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.Supplier
