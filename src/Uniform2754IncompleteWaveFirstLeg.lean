import Uniform2754IncompleteWaveLastLeg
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
variable {k : Fin 3} {r : Ticket} {b : Bucket n} {l : Leg n} {u : Stage n} {z : Slip n}

structure Leg.Physical (l : Leg n) (k : Fin 3) (r : Ticket) (b : Bucket n) (B : ℕ) : Prop where
  seen : l.u.Seen k r b B
  valid : l.Valid B
  matched : l.u.matched (Event.tapes k b) (Event.path k r) B l.z

def firstLeg (h : u.Seen k r b 28) (a : l.Physical k r b 32)
    (choice : z ∈ u.choices 28 (penaltyAt 28 l.late))
    (fit : u.matched (Event.tapes k b) (Event.path k r) 28 z) : Leg n :=
  let c := joinStages (u:=u) (v:=l.u) h.model a.seen.model z.names
    (u.free choice).1 fit.2 (l.z.part true) l.late
    (fun _ m => Slip.first (l.u.tags a.valid.choice) a.matched.1 m)
    (by
      have d := l.disjoint a.valid
      rw [l.earlyEq,l.owners] at d
      exact d)
  ⟨u,z,c,rfl,liveHandoff (u:=u) (v:=l.u) h.model a.seen.model,rfl⟩

theorem firstValid (h : u.Seen k r b 28) (a : l.Physical k r b 32)
    (choice : z ∈ u.choices 28 (penaltyAt 28 l.late))
    (fit : u.matched (Event.tapes k b) (Event.path k r) 28 z) :
    let t := firstLeg h a choice fit
    t.Physical k r b 28 ∧ t.Links l :=
  ⟨⟨h,⟨h.valid,choice⟩,fit⟩,rfl,rfl,rfl⟩

theorem Leg.Links.total {t : Leg n} (links : t.Links l) :
    t.early ∪ t.late = (t.u.owners ∪ t.z.names) ∪ (l.early ∪ l.late) := by
  rw [t.total,t.owners,t.repairs,←links.fresh,←links.late,Leg.early,links.centers]
  have h : t.c.I ⊆ t.u.owners := t.owners ▸ t.c.live
  ext i
  have inc : i ∈ t.c.I → i ∈ t.u.owners := fun m => h m
  simp only [mem_union]
  tauto

#print axioms firstValid
#print axioms Leg.Links.total
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
