import Uniform2754IncompleteWaveUnspent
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
namespace Leg
variable {l : Leg n} {j : Fin n} {B : ℕ}

def touched (l : Leg n) := l.u.owners ∪ l.z.names

theorem idle (h : j ∉ l.touched) (B : ℕ) : l.point B j = 1 := by
  have o : j ∉ l.u.owners := fun m => h (mem_union_left _ m)
  have z : j ∉ l.z.names := fun m => h (mem_union_right _ m)
  have d : j ∉ l.c.ordinary := fun m => o (mem_sdiff.mp (l.ordinarySub m)).1
  simp [point,o,z,d]

theorem ordinaryPoint (used : j ∈ l.u.owners) (gone : j ∉ l.c.Z) (B : ℕ) :
    l.point B j = bitCost (l.u.x j).1 := by
  have z := disjoint_left.mp l.separate used
  simp [point,used,z,Transfer.ordinary,gone]

theorem earlyOwner (used : j ∈ l.u.owners) : j ∈ l.early := by
  rw [l.earlyEq,l.owners]
  exact mem_union_left _ used

end Leg
namespace Itinerary
variable {i : Itinerary n} {k : Fin 3} {r : Ticket} {b : Bucket n} {B : ℕ}
variable {j : Fin n} {w : Shape n} {bs : List Bool}

theorem ownership (m : i.matched k B r b) :
    i.own = (if B = 28 then i.first.touched else ∅) ∪ (i.last.touched ∪ i.endSet) := by
  obtain ⟨a,h⟩ := closed m
  have last : i.last.early ∪ i.last.late = i.last.touched ∪ i.endSet := by
    rw [h.fin.total,h.endEq,Leg.touched]
  obtain ⟨_,_,_,u⟩ := m
  rcases u with ⟨rfl,_,links,_⟩|⟨rfl,eq,_⟩
  · simp only [own,links.total,last,if_true,Leg.touched]
  rw [own,eq,last,if_neg (by decide : ¬32=28),empty_union]

theorem terminalSolo (stop : B ≤ 32) (own : j ∈ i.own) (term : j ∈ i.endSet)
    (firstFree : B = 28 → j ∉ i.first.touched) (lastFree : j ∉ i.last.touched) :
    MassBound (i.Observed k B bs w j) (i.point B w j) := by
  have f : (if B = 28 then i.first.point 28 j else 1) = 1 := by
    split
    next h => exact Leg.idle (firstFree h) _
    rfl
  rw [point,f,Leg.idle lastFree,if_pos term,one_mul,one_mul]
  exact terminalOnly stop own term

#print axioms ownership
#print axioms terminalSolo
end Itinerary
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
