import Uniform2754IncompleteWaveEndGuard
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
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r : Ticket} {b : Bucket n} {s T : Finset (Fin n)}
variable {M N : ℕ} {x y : Fin n → Choice} {m l : MaskRow s} {e w : Shape n}

theorem forcedSets (L : Lists 36 k r b s) (ok : Forced k r b s)
    (a : WordWitness 36 k r b s 36 m x M) (d : WordWitness 36 k r b s 40 l y N)
    (f : (from36 L x y M N e).freshSet 36 s = newcomer k r b s) :
    let c := from36 L x y M N e
    c.Partition 36 s ∧ c.repairMatch 36 e ∧ c.ordinaryLabels 36 = Terminal.active s x ∪ Terminal.added s y false := by
  intro c
  have o : c.ordinaryLabels 36 = Terminal.active s x ∪ Terminal.added s y false := by
    change Terminal.added s x true ∪ Terminal.added s y false = _
    rw [paidAdded]
  obtain ⟨key,dis⟩ := L.wordSplit le_rfl a.fail d.fail
  have r : c.repairSet 36 = L.keySet := key.symm
  obtain ⟨p,q⟩ := Forced.parts L ok
  rw [ordinary36 a.models d.models] at p
  change c.freshSet 36 s = _ at f
  refine ⟨⟨by rw [o,r,f];exact p,by rw [r,f];exact q,dis⟩,⟨?_,?_⟩,o⟩
  · exact fun i hi => ((wordEntry L 36 M x true e).trimRole i hi).symm
  exact fun i hi => ((wordEntry L 40 N y false e).trimRole i hi).symm

theorem forcedFit (L : Lists 36 k r b s) (ok : Forced k r b s)
    (eq : e.1 = readBits r 36 (46-36)) (cs : ∀ i ∈ s, contact k 36 r (b i) (e.2 i))
    (off : ∀ i ∉ s, e.2 i = ⟨0,0,[]⟩)
    (a : WordWitness 36 k r b s 36 m x M) (d : WordWitness 36 k r b s 40 l y N)
    (f : (from36 L x y M N e).freshSet 36 s = newcomer k r b s)
    (sub : T ⊆ survivor k r b s) (g : guardShape k r b T (newcomer k r b s) w)
    (freshEq : ∀ i ∈ newcomer k r b s, e.2 i = reframe 36 e.1 (w.2 i))
    (p : ℕ → ℚ≥0 × ℚ≥0) (U : Finset (Fin n)) :
    (from36 L x y M N e).Fits p 36 (readBits r 36 (44-36)) s U T w e := by
  obtain ⟨sets,rep,o⟩ := forcedSets L ok a d f
  have t : T ⊆ Terminal.liveSet (Terminal.active s y) y := by rwa [←survivorEq d.models]
  have two (i) (hi : i ∈ T) : (w.2 i).bits = readBits (b i) 44 2 :=
    congrArg Role.bits (g.2.2.1 i hi)
  refine ⟨sets,rep,by rw [eq,g.1,splitTarget (by decide : 36 ≤ 44)],
    by rw [eq];exact (readBitsOk ..).1,off,by rw [f];exact freshEq,?_,?_,?_,?_⟩
  · rw [o,activeUnion a.models d.models]
    exact (t.trans (filter_subset ..)).trans subset_union_right
  · exact fun i hi => (congrArg List.length (two i hi)).trans (readBitsOk ..).1
  · rw [o]
    exact tails36 eq a.models d.models cs t two
  rw [o,Ledger.prices,if_pos rfl,Ledger.early]
  have v : (from36 L x y M N e).first.arrivals = Terminal.active s x := paidAdded s x
  rw [v]
  exact heads36 p U e.1 a.models d.models


namespace Itinerary
variable {i : Itinerary n} {a : Ending n}

theorem Closed.fit (h : i.Closed k r b a) (small : n ≤ 28)
    (sub : T ⊆ survivor k r b a.s) (g : guardShape k r b T (newcomer k r b a.s) w)
    (freshEq : ∀ j ∈ newcomer k r b a.s, a.e.2 j = reframe 36 a.e.1 (w.2 j))
    (p : Price) :
    i.ledger.Fits p 36 (readBits r 36 8) i.endSet ∅ T w a.e := by
  have u := h.fin.ending
  obtain ⟨L,x,y,hx,hy⟩ := u.records
  have eq : i.ledger = from36 L a.x.runs a.y.runs a.x.mask a.y.mask a.e := by
    rw [ledger,at36,h.one,h.two,h.fin.live]
    have nx : a.x.next (incoming k r b) = prior a.s a.y.runs false := by
      rw [←u.forced.priorEq x.models,Terminal.priorEq x.models y.models]
      have v : a.x.arrivals = Terminal.added a.s a.x.runs false := congrArg Entry.arrivals hx
      rw [Entry.next,v,(activeDecomp ..).1]
    rw [nx]
    have v : incoming k r b ∪ a.x.arrivals = Terminal.active a.s a.x.runs := by
      have f : a.x.arrivals = Terminal.added a.s a.x.runs false := congrArg Entry.arrivals hx
      rw [←u.forced.priorEq x.models,f,(activeDecomp ..).1]
    rw [v,hx,hy]
    simp only [from36,wordEntry,Entry.trim,paidAdded]
    rfl
  have f := h.fresh small
  rw [eq,h.endEq] at f ⊢
  exact forcedFit L u.forced u.bits u.contacts u.off x y f sub g freshEq p ∅

#print axioms Closed.fit
end Itinerary
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
