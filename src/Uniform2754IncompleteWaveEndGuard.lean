import Uniform2754IncompleteWaveEndLedger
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
variable {i : Itinerary n} {k : Fin 3} {B : ℕ} {b : Bucket n} {r : Ticket} {a : Ending n}

structure Closed (i : Itinerary n) (k : Fin 3) (r : Ticket) (b : Bucket n) (a : Ending n) : Prop where
  fin : Finishes k r b a i.last
  one : i.x = a.x
  two : i.y = a.y

theorem closed (h : i.matched k B r b) : ∃ a : Ending n, i.Closed k r b a := by
  obtain ⟨a,x,y,v⟩ := h
  exact ⟨a,v.elim (fun u => u.2.2.2) (fun u => u.2.2),x,y⟩

theorem Closed.endEq (h : i.Closed k r b a) : i.endSet = a.s := by
  rw [endSet,h.fin.live,h.fin.older,union_sdiff_of_subset h.fin.ending.forced.keep]

theorem Closed.fresh (h : i.Closed k r b a) (small : n ≤ 28) :
    i.ledger.freshSet 36 i.endSet = newcomer k r b a.s := by
  rw [i.freshEq,h.one,h.two,h.fin.older]
  exact (h.fin.ending.valid small).2.2.1

theorem Closed.surv (h : i.Closed k r b a) (small : n ≤ 28) :
    i.ledger.survivors = survivor k r b a.s := by
  change i.y.next (i.x.next i.last.c.I) = _
  rw [h.one,h.two,h.fin.live]
  exact (h.fin.ending.valid small).2.2.2

theorem Closed.guard (h : i.Closed k r b a) (small : n ≤ 28) :
    i.ledger.GuardOK 36 i.endSet := by
  obtain ⟨T,_,le,_⟩ := h.fin.ending.forced.guard
  constructor
  · rw [h.surv small,h.fresh small]
    exact disjoint_left.mpr fun j hj m => (mem_filter.mp m).2.2 (mem_filter.mp hj).2
  · rw [h.fresh small]
    omega
  rw [h.surv small,h.fresh small,h.endEq]
  exact union_subset (filter_subset ..) (filter_subset ..)

theorem endSub (h : i.matched k B r b) : i.endSet ⊆ i.own := by
  obtain ⟨a,x,y,v⟩ := h
  have f : Finishes k r b a i.last := v.elim (fun u => u.2.2.2) (fun u => u.2.2)
  rw [(show i.Closed k r b a from ⟨f,x,y⟩).endEq,own]
  rcases v with ⟨_,_,links,_⟩|⟨_,e,_⟩
  · rw [links.total,f.total]
    exact subset_union_right.trans subset_union_right
  rw [e,f.total]
  exact subset_union_right

def endDraw (i : Itinerary n) (R : Roots) (bs : List Bool) (z : EndRow i.own) :=
  let p := rates R 0 0 0
  i.ledger.staticFee p 36 ∅ *
    drawTotal p 36 bs i.ledger.survivors (i.ledger.freshSet 36 i.endSet) ∅ z

theorem endMean {R : Roots} (ok : Terminal.Rates R) (small : n ≤ 28)
    (h : i.matched k B r b) (bs : List Bool) : avg (i.endDraw R bs) ≤ i.terminalBits R := by
  obtain ⟨e,u⟩ := closed h
  have g := u.guard small
  have v := u.fin.endFits small
  rw [←u.one,←u.two] at v
  rw [i.ledgerFee R v]
  unfold endDraw
  rw [avgTimes]
  refine mul_le_mul_of_nonneg_left ?_ (i.ledger.staticNN ..)
  have d := drawBound (B:=36) (s:=i.own) (a:=0) (r:=0) (U:=∅) ok (by decide)
    le_rfl (by simp) bs g.sep (empty_subset _) g.small (g.inc.trans (endSub h))
  simpa only [tailBill,Terminal.factor,endState,inter_empty,card_empty,Nat.sub_zero,
    finish] using d

#print axioms endMean
end Itinerary
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
