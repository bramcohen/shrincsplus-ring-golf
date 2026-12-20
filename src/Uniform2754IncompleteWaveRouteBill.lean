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
open _root_.Uniform2754.IncompleteRows (Roots)

namespace Itinerary
variable {B : ℕ} {bs : List Bool} {I J : Finset (Fin n)} {i j : Itinerary n}

structure Ready (i : Itinerary n) (B : ℕ) (bs : List Bool) (I J : Finset (Fin n)) : Prop where
  names : i.first.early = I ∧ i.first.late = J
  start : B = 28 → i.first.Valid 28 ∧ i.first.Links i.last
  same : B = 32 → i.first = i.last
  last : i.last.Valid 32
  tail : i.last.EndFits bs i.x i.y
  clean : i.x.clean ∧ i.y.clean

theorem ready {k : Fin 3} {r : Ticket} {b : Bucket n}
    (small : n ≤ 28) (h : i.matched k B r b) :
    i.Ready B (readBits r 36 8) i.first.early i.first.late := by
  obtain ⟨a,x,y,u⟩ := h
  have f : Finishes k r b a i.last := u.elim (fun v => v.2.2.2) (fun v => v.2.2)
  refine ⟨⟨rfl,rfl⟩,?_,?_,f.physical.valid,?_,?_⟩
  · intro h
    rcases u with ⟨_,p,d,_⟩|⟨e,_⟩
    · exact ⟨p.valid,d⟩
    omega
  · intro h
    rcases u with ⟨e,_⟩|⟨_,p,_⟩
    · omega
    exact p
  · rw [x,y]
    exact f.endFits small
  obtain ⟨L,_,_,a₁,a₂⟩ := f.ending.records
  rw [x,y,a₁,a₂]
  exact ⟨Entry.trimmed _,Entry.trimmed _⟩

theorem unique (a : i.Ready B bs I J) (b : j.Ready B bs I J)
    (first : i.first = j.first) (last : i.last = j.last)
    (x : i.x.agrees j.x) (y : i.y.agrees j.y) : i = j := by
  have one := a.tail.one.state
  rw [last] at one
  have ex := Entry.cleanEq a.clean.1 b.clean.1 x one b.tail.one.state
  have two := a.tail.two.state
  rw [last,ex] at two
  have ey := Entry.cleanEq a.clean.2 b.clean.2 y two b.tail.two.state
  cases i
  cases j
  rw [Itinerary.mk.injEq]
  exact ⟨first,last,ex,ey⟩

def price (i : Itinerary n) (R : Roots) (B : ℕ) :=
  let p := i.last.closeFee R i.x i.y
  if B = 28 then i.first.fee 28 p else p

theorem priceLe {R : Roots} (ok : Terminal.Rates R) (check : SeedChecks) (branch : B = 28 ∨ B = 32)
    (small : n ≤ 28) (A : Finset (Itinerary n)) (val : ∀ i ∈ A, i.Ready B bs I J) :
    ∑ i ∈ A, i.price R B ≤ bill B I.card J.card := by
  rcases branch with rfl|rfl
  · exact Leg.bill28 ok check bs small I J A first last x y
      (fun i hi => ((val i hi).start rfl).1) (fun i hi => (val i hi).names)
      (fun i hi => (val i hi).last) (fun i hi => ((val i hi).start rfl).2)
      (fun i hi => (val i hi).tail) (fun i hi j hj => unique (val i hi) (val j hj))
  refine Leg.bill32 ok check bs small I J A last x y (fun i hi => (val i hi).last)
    ?_ (fun i hi => (val i hi).tail) ?_
  · intro i hi
    rw [←(val i hi).same rfl]
    exact (val i hi).names
  intro i hi j hj h
  exact unique (val i hi) (val j hj)
    (((val i hi).same rfl).trans (h.trans ((val j hj).same rfl).symm)) h

#print axioms ready
#print axioms priceLe
end Itinerary
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
