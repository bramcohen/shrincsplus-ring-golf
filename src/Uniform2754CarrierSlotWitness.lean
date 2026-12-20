import Uniform2754CarrierSlotRow
import Uniform2754CarrierSlotCounts
import Uniform2754CarrierWordBound

/-! A physical bin supplies a path of the same shape, slot word and fee.
The initial load counts the participants before stamping. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open _root_.Uniform2754.CarrierSlot
open scoped Classical
noncomputable section
namespace Coins.Account.CarrierFinite
open Colors Wide.Repair.Hybrid PhysicalRanks Rolling CarrierSupply CarrierAccept
variable {n g q f d : ℕ} {M : Policies} {z : Lanes n} {b : Bin n}
set_option maxHeartbeats 2200000

def slotPlan (M : Policies) (g q f d : ℕ) (p : Census) :=
  schedule (M d (p.b+p.c+p.d)) g q f d

def slotIndex (σ : CarrierAccept.Shape) : _root_.Uniform2754.CarrierSlot.Index :=
  (σ.2.2.2.1,σ.2.2.2.2.1,σ.2.2.2.2.2)

theorem opened_eq (ok : b.available g q f d M z) :
    (participants b.Y.run).card = (binBlock g d b).k + (binBlock g d b).fresh := by
  let x := chart g d b
  have real : x.real g q f d M z := ⟨b,ok,rfl⟩
  have dis : Disjoint (find z .centered) (x.new z) := by
    refine disjoint_left.mpr fun i hi hn => ?_
    exact Lane.noConfusion ((mem_filter.mp hi).2.symm.trans (mem_filter.mp (mem_inter.mp hn).1).2)
  have cen : x.w.k = (census z).centers := congrArg Census.centers (chartLaw ok).2.2.1
  change (participants x.run).card = x.w.k + x.w.fresh
  rw [participants_eq real,card_union_of_disjoint dis,(mem_powersetCard.mp (fresh_size real)).2,
    cen,findCard]
  rfl

theorem slot_witness (ok : b.available g q f d M z) :
    let t := stripOf g d z b
    ∃ xs ∈ _root_.Uniform2754.CarrierSlot.paths (slotPlan M g q f d b.P) t.mask
        ((binBlock g d b).k + (binBlock g d b).fresh),
      slots (slotKey t) = _root_.Uniform2754.CarrierSlot.word xs ∧
      _root_.Uniform2754.CarrierSlot.index xs = slotIndex (shapeOf (binBlock g d b)) ∧
      rowPrice xs = slotFee (slotKey t) := by
  intro t
  let P := M d (b.P.b+b.P.c+b.P.d)
  have rules : strict P g q f d b.Y.mask (participants b.Y.run) b.Y.row ∧
      schema P g q f d b.Y.mask (participants b.Y.run) b.Y.row := by
    unfold P
    obtain ⟨u,_,hu,rfl⟩ := ok
    exact ⟨hu.2.1,hu.2.2.1⟩
  let xs := rowOf b.M d g b.Y.mask b.Y.row
  have mem := row_mem b.M rules.2 rules.1
  rw [opened_eq ok] at mem
  obtain ⟨layout,ps,ticket⟩ := row_details b.M rules.2
  have parts : rowParts xs = partsOf b.M (b.Y.sheet g d) := ps
  refine ⟨xs,mem,?_,?_,?_⟩
  · unfold _root_.Uniform2754.CarrierSlot.word
    rw [parts,part_sizes]
    exact Prod.ext layout.symm rfl
  · unfold _root_.Uniform2754.CarrierSlot.index
    rw [parts]
    obtain ⟨a,e,l⟩ := slot_counts ok
    exact Prod.ext a (Prod.ext e l)
  · rw [row_price,parts,part_price]
    change (xs.map Entry.ticket).prod * _ = b.Y.marks g d b.M / (perm (stType (b.sheet g d)) : ℚ)
    rw [marks_eq ok,show (xs.map Entry.ticket).prod = _ from ticket,mul_div_assoc]
    rfl

#print axioms slot_witness
end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
