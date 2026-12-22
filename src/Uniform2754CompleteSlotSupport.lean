import Uniform2754CompleteSlotRecords
import Uniform2754CompleteSlotTotals
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
namespace Coins.Account.CarrierFinite
open Colors Rolling CarrierSupply CarrierAccept PhysicalRanks Wide.Repair.Hybrid
variable {n g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census} {σ : CarrierAccept.Shape}

theorem openedCount {x : Colors.Chart n} (h : x.real g q f d M z) :
    (participants x.run).card = x.w.k + x.w.fresh := by
  have dis : Disjoint (find z .centered) (x.new z) := by
    apply disjoint_left.mpr
    intro i hi hj
    exact Lane.noConfusion ((mem_filter.mp hi).2.symm.trans (mem_filter.mp (mem_inter.mp hj).1).2)
  rw [participants_eq h,card_union_of_disjoint dis,(mem_powersetCard.mp (fresh_size h)).2]
  obtain ⟨b,hb,rfl⟩ := h
  have eq := congrArg Rolling.Census.centers (chartLaw hb).2.2.1
  change (chart g d b).w.k = (census z).centers at eq
  rw [eq,findCard]
  rfl

def slotSupport (g q f d : ℕ) (M : Policies) (p : Census) (σ : CarrierAccept.Shape)
    (m : Mask) : Finset SlotWord :=
  (slotCodes d g q f (M d (p.b+p.c+p.d)) m (σ.1 + σ.2.1)).filter fun w =>
    sizeTotal w.2 = σ.2.2.2.1 ∧ draws false w.2 + σ.2.2.2.2.1 = σ.2.2.2.1 ∧
      returnTotal w.2 = σ.2.2.2.2.2

theorem slotSupport_mem {t : Colors.Strip} (h : t ∈ strips g q f d M z p σ) :
    slots (slotKey t) ∈ slotSupport g q f d M p σ t.mask := by
  rw [← (strip_spec h).1]
  obtain ⟨b,⟨av,rfl,_⟩,rfl⟩ := mem_strips.mp h
  obtain ⟨marks,returns⟩ := markCounts av
  refine mem_filter.mpr ⟨?_,marks,lateCount av,returns⟩
  have e := openedCount (x:=chart g d b) (g:=g) (q:=q) (f:=f) (d:=d) (M:=M) (z:=z)
    ⟨b,av,rfl⟩
  change _ ∈ slotCodes d g q f _ _ ((chart g d b).w.k+(chart g d b).w.fresh)
  rw [← e]
  obtain ⟨u,_,v,rfl⟩ := av
  exact slotCodes_mem (groupOf g d u).M v.2.2.1 v.2.1

#print axioms slotSupport_mem

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
