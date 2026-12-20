import Uniform2754IncompleteWaveSurvivor
import Uniform2754IncompleteWaveRepeat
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
variable {i : Itinerary n} {k : Fin 3} {B : ℕ} {bs : List Bool} {j : Fin n}
variable {w : Shape n} {r : Ticket} {b : Bucket n}

theorem lastSurvivor (m : i.matched k B r b) (own : j ∈ i.own) (hit : j ∈ i.last.c.I)
    (free : B = 28 → j ∉ i.first.touched) :
    MassBound (i.Observed k B bs w j) (i.point B w j) := by
  have f : (if B = 28 then i.first.point 28 j else 1) = 1 := by
    split
    next h => exact Leg.idle (free h) _
    rfl
  have last : j ∈ i.endSet := mem_union_left _ hit
  have used := hit
  rw [i.last.live,Stage.survivors,Terminal.liveSet,mem_filter] at used
  have gone := disjoint_left.mp i.last.c.unpaid hit
  rw [point,f,Leg.ordinaryPoint used.1 gone,if_pos last,one_mul]
  have start : B+(if j ∈ i.late then 4 else 0) ≤ 32 := by
    have d := (i.valid m).2.2
    obtain ⟨_,_,_,u⟩ := m
    rcases u with ⟨rfl,_⟩|⟨rfl,eq,_⟩
    · split <;> decide
    have early := Leg.earlyOwner used.1
    rw [←eq] at early
    rw [if_neg (disjoint_left.mp d early)]
  have lo : B ≤ 32 := by omega
  let turns := bs ++ w.1.drop 8
  apply shiftMass (k:=k) (bs:=turns) (d:=if j ∈ i.late then 4 else 0) lo
    (survivorMass (k:=k) (bs:=turns.drop (32-B)) (w:=w.2 j) (by decide : 32+4 ≤ 44) used.2)
  rintro _ ⟨e,z,rfl⟩
  have target := (extTarget lo z).1
  obtain ⟨s,c,a,_,u,eq,_,rfl⟩ := z
  have tr : turns = readBits s B (46-B) := target.symm
  have tail : (w.2 j).bits = readBits (c j) 36 10 := by
    rw [←eq]
    have center : j ∈ incoming k s c := u.fin.live ▸ hit
    exact congrArg Role.bits (uniqueContact le_rfl (u.fin.ending.contacts j (u.endEq ▸ last))
      (incomingContact center))
  refine ⟨s,c j,snapshotRole k 32 0 s (c j),⟨s,c j,?_,
    u.fin.physical.seen.model j (mem_univ _),tail,rfl⟩,tr,⟨?_,snapshotVisit _ _⟩,start,?_⟩
  · rw [tr,tailTarget lo (by decide)]
  · simp only [snapshotRole,(readBitsOk ..).1]
  simp only [snapshot,if_pos own]

#print axioms lastSurvivor
end Itinerary
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
