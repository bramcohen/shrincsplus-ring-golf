import Uniform2754IncompleteWaveRoute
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
variable {k : Fin 3} {r : Ticket} {b : Bucket n} {B : ℕ} {s A : Finset (Fin n)}
variable {x : Fin n → Choice} {w : ℕ}

structure Observed (r : Ticket) (b : Bucket n) (s A : Finset (Fin n)) (w : ℕ)
    (x : Fin n → Choice) : Prop where
  sub : A ⊆ s
  masks : ∀ i ∈ A, (x i).2 = physicalMask w r (b i)

theorem Observed.small (h : Observed r b s A w x) : ∀ i ∈ A, (x i).2 < 16 := by
  intro i hi
  rw [h.masks i hi]
  unfold physicalMask
  dsimp only
  split
  · exact _root_.Uniform2754.IncompleteLaw.cmpMask_lt _ _
  decide

theorem Observed.align (h : Observed r b s A w x) {m : MaskRow s}
    (eq : ∀ i : s, (m i).val = physicalMask w r (b i.val)) : aligned A x m :=
  fun i hi => (eq i).trans (h.masks i.val hi).symm

theorem Ending.Realizes.observed {a : Ending n} (h : a.Realizes k r b) (sub : a.s ⊆ s) :
    Observed r b s (incoming k r b ∪ a.x.arrivals) 9 a.x.runs ∧
    Observed r b s (a.x.next (incoming k r b) ∪ a.y.arrivals) 10 a.y.runs := by
  obtain ⟨L,u,v,ex,ey⟩ := h.records
  have f : incoming k r b ∪ a.x.arrivals = Terminal.active a.s a.x.runs := by
    rw [←h.forced.priorEq u.models]
    have t : a.x.arrivals = Terminal.added a.s a.x.runs false := by
      exact congrArg Entry.arrivals ex
    rw [t,(activeDecomp ..).1]
  have g : a.x.next (incoming k r b) ∪ a.y.arrivals = Terminal.active a.s a.y.runs := by
    have t : a.y.arrivals = Terminal.added a.s a.y.runs false := by
      exact congrArg Entry.arrivals ey
    rw [Entry.next,f,←Terminal.priorEq u.models v.models,t,(activeDecomp ..).1]
  rw [f,g]
  have inc (y : Fin n → Choice) : Terminal.active a.s y ⊆ a.s := filter_subset _ _
  exact ⟨⟨(inc _).trans sub,fun i hi => (u.align ⟨i,inc _ hi⟩ hi).symm⟩,
    ⟨(inc _).trans sub,fun i hi => (v.align ⟨i,inc _ hi⟩ hi).symm⟩⟩

namespace Itinerary
variable (i : Itinerary n)
def at36 := i.last.c.I ∪ i.x.arrivals
def at40 := i.x.next i.last.c.I ∪ i.y.arrivals

theorem observed (h : i.matched k B r b) :
    (B = 28 → Observed r b i.own i.first.u.owners 7 i.first.u.x) ∧
    Observed r b i.own i.last.u.owners 8 i.last.u.x ∧
    Observed r b i.own i.at36 9 i.x.runs ∧ Observed r b i.own i.at40 10 i.y.runs := by
  obtain ⟨a,hx,hy,d⟩ := h
  have f : Finishes k r b a i.last := d.elim (fun v => v.2.2.2) (fun v => v.2.2)
  have inc : (i.last.u.owners ∪ i.last.z.names) ∪ a.s ⊆ i.own := by
    rw [←f.total,own]
    rcases d with ⟨_,_,links,_⟩|⟨_,eq,_⟩
    · rw [links.total]
      exact subset_union_right
    rw [eq]
  refine ⟨?_,⟨subset_union_left.trans (subset_union_left.trans inc),f.physical.seen.masks⟩,?_⟩
  · intro b0
    rcases d with ⟨_,p,_⟩|⟨e,_⟩
    · refine ⟨?_,p.seen.masks⟩
      rw [own,i.first.total,i.first.owners]
      exact subset_union_left.trans subset_union_left
    omega
  rw [at36,at40,f.live,hx,hy]
  exact f.ending.observed (subset_union_right.trans inc)

#print axioms observed
end Itinerary
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
