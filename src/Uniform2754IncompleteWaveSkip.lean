import Uniform2754IncompleteWaveTailView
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
variable {i : Itinerary n} {k : Fin 3} {bs : List Bool} {j : Fin n}
variable {w : Shape n} {r : Ticket} {b : Bucket n}

theorem skipFirst (tail : RoleBound k n 32) (m : i.matched k 28 r b)
    (own : j ∈ i.own) (free : j ∉ i.first.touched) :
    MassBound (i.Observed k 28 bs w j) (i.point 28 w j) := by
  have later : j ∈ i.tailView.own := by
    have mem := own
    rw [ownership m,if_pos rfl] at mem
    rw [ownership (tailMatch m),if_neg (by decide : ¬32 = 28),empty_union]
    exact (mem_union.mp mem).resolve_left free
  have base : MassBound (i.tailView.Observed k 32 (bs.drop 4) w j)
      (i.tailView.point 32 w j) := tail _ _ _ _ later
  rw [tailPoint,Leg.idle free,one_mul]
  apply shiftMass (k:=k) (bs:=bs ++ w.1.drop 8) (d:=if j ∈ i.late then 4 else 0)
    (by decide : 28 ≤ 32) base
  rintro _ ⟨e,z,rfl⟩
  have target := (extTarget (by decide : 28 ≤ 32) z).1
  obtain ⟨s,c,a,h,closedA,eq,stem,rfl⟩ := z
  refine ⟨s,c j,_,tailObservation later h closedA eq stem,target.symm,
    ⟨?_,snapshotVisit _ _⟩,?_,?_⟩
  · simp only [snapshotRole,(readBitsOk ..).1]
    split <;> decide
  · simp only [snapshotRole]
    split_ifs <;> decide
  simp only [snapshot,if_pos own]

#print axioms skipFirst
end Itinerary
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
