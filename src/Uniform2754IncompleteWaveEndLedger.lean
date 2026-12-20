import Uniform2754IncompleteWaveBitFee
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open Terminal
open _root_.Uniform2754.IncompleteRows (Roots)
namespace Itinerary
variable (i : Itinerary n)

def endSet := i.last.c.I ∪ i.last.c.Z

def ledger : Ledger n :=
  ⟨{i.x with arrivals := i.at36},i.x.next i.last.c.I,i.y⟩

theorem remaining :
    i.ledger.left 36 i.endSet = i.x.remaining i.last.c.Z := by
  change ((i.last.c.I ∪ i.last.c.Z) \ (i.last.c.I ∪ i.x.arrivals)) \ i.x.repairs =
    (i.last.c.Z \ i.x.arrivals) \ i.x.repairs
  ext j
  have h : j ∈ i.last.c.I → j ∉ i.last.c.Z := fun m => disjoint_left.mp i.last.c.unpaid m
  simp only [mem_sdiff,mem_union]
  tauto

theorem freshEq : i.ledger.freshSet 36 i.endSet = i.y.remaining (i.x.remaining i.last.c.Z) := by
  rw [Ledger.freshSet,i.remaining]
  rfl

theorem centersEq (R : Roots) {bs : List Bool} (h : i.last.EndFits bs i.x i.y) :
    let p := rates R 0 0 0
    wordBits p ∅ 0 ∅ i.at36 i.x.runs =
      wordBits p ∅ 0 i.last.c.I i.x.arrivals i.x.runs := by
  intro p
  have d := i.last.c.unpaid.mono_right h.one.arrivals
  rw [wordBits,prod_empty,one_mul,at36,prod_union d,wordBits]
  congr 1
  exact prod_congr rfl fun j _ => by
    simp [entryCost,arrivalPrice,p,rates,_root_.Uniform2754.IncompleteRows.price]

theorem ledgerFee (R : Roots) {bs : List Bool} (h : i.last.EndFits bs i.x i.y) :
    let p := rates R 0 0 0
    i.terminalBits R = i.ledger.staticFee p 36 ∅ *
      tailBill (finish p) i.ledger.survivors (i.ledger.freshSet 36 i.endSet) ∅ := by
  intro p
  rw [i.freshEq]
  change _ = ((wordBits p ∅ 0 ∅ i.at36 i.x.runs *
    wordBits p ∅ 4 (i.x.next i.last.c.I) i.y.arrivals i.y.runs) *
    (rowFee p i.x.repairs ∅ i.x.shape * rowFee p i.y.repairs ∅ i.y.shape)) *
    tailBill (finish p) (i.y.next (i.x.next i.last.c.I))
      (i.y.remaining (i.x.remaining i.last.c.Z)) ∅
  rw [i.centersEq R h]
  simp only [terminalBits,p]
  ring

#print axioms ledgerFee
end Itinerary
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
