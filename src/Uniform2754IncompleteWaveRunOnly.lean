import Uniform2754IncompleteWaveRunMass
import Uniform2754IncompleteWaveShiftMass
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
namespace Itinerary
variable {i : Itinerary n} {k : Fin 3} {B C : ℕ} {bs : List Bool} {j : Fin n}
variable {w : Shape n} {l : Leg n}

theorem tailTarget {r : Ticket} (lo : B ≤ C) (hi : C ≤ 46) :
    (readBits r B (46-B)).drop (C-B) = readBits r C (46-C) := by
  rw [show 46-B=C-B+(46-C) by omega,splitRead,Nat.add_sub_of_le lo]
  simpa only [(readBitsOk ..).1] using List.drop_left
    (l₁ := readBits r B (C-B)) (l₂ := readBits r C (46-C))

theorem runOnly (stop : B ≤ 32) (hi : C+4 ≤ 44)
    (own : j ∈ i.own) (used : j ∈ l.u.owners)
    (start : B+(if j ∈ i.late then 4 else 0) ≤ C)
    (leg : ∀ r b, i.matched k B r b → l.Physical k r b C) :
    MassBound (i.Observed k B bs w j) (bitCost (l.u.x j).1) := by
  let turns := bs ++ w.1.drop 8
  have lo : B ≤ C := by omega
  have active : (l.u.x j).1 ≠ .dark := (mem_filter.mp used).2
  apply shiftMass (k:=k) (bs:=turns) (d:=if j ∈ i.late then 4 else 0) lo
    (runMass (bs:=turns.drop (C-B)) (k:=k) hi active)
  rintro _ ⟨e,z,rfl⟩
  have target := (extTarget stop z).1
  obtain ⟨r,b,_,m,_,_,_,rfl⟩ := z
  have eq : turns = readBits r B (46-B) := target.symm
  refine ⟨r,b j,snapshotRole k C 0 r (b j),⟨r,b j,?_,
    (leg r b m).seen.model j (mem_univ _),rfl⟩,eq,⟨?_,snapshotVisit _ _⟩,?_,?_⟩
  · rw [eq,tailTarget lo (by omega)]
  · simp only [snapshotRole,(readBitsOk ..).1]
    omega
  · exact start
  simp only [snapshot,if_pos own]

#print axioms runOnly
end Itinerary
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
