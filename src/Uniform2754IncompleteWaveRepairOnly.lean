import Uniform2754IncompleteWaveTestSnap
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
variable {i : Itinerary n} {k : Fin 3} {B C : ℕ} {bs : List Bool} {w : Shape n}
variable {j : Fin n} {l : Leg n} {r : Ticket} {b : Bucket n}

theorem repairOnly (stop : B ≤ 32) (lo : B ≤ C) (hi : C ≤ 32)
    (m : i.matched k B r b) (own : j ∈ i.own) (used : j ∈ l.z.names)
    (gone : j ∉ l.c.Z)
    (start : B+(if j ∈ i.late then 4 else 0) ≤ C+(if j ∈ l.late then 4 else 0))
    (leg : ∀ r b, i.matched k B r b → l.Physical k r b C) :
    MassBound (i.Observed k B bs w j) (l.point C j) := by
  obtain ⟨t,X,sel⟩ := Slip.selected used
  have phy := leg r b m
  have rate := sel.fits _ (l.u.rated phy.valid.choice)
  rw [Leg.timing phy.valid sel] at start
  rw [Leg.chargePick used sel,show (j ∈ l.c.Z) = False from eq_false gone]
  let turns := bs ++ w.1.drop 8
  apply shiftMass (k:=k) (bs:=turns) (d:=if j ∈ i.late then 4 else 0) lo
    (Test.snapMass (k:=k) hi rate (turns.drop (C-B)))
  rintro _ ⟨e,z,rfl⟩
  have target := (extTarget stop z).1
  obtain ⟨s,c,_,h,_,_,_,rfl⟩ := z
  have eq : turns = readBits s B (46-B) := target.symm
  have suffix : turns.drop (C-B) = readBits s C (46-C) := by
    rw [eq,tailTarget lo (by omega)]
  refine ⟨s,c j,snapshotRole k C t.delay s (c j),testSnap hi suffix (leg s c h) sel,
    eq,⟨?_,snapshotVisit _ _⟩,start,?_⟩
  · have small : t.delay ≤ 4 := by unfold Test.delay; split <;> omega
    simp only [snapshotRole,(readBitsOk ..).1]
    omega
  simp only [snapshot,if_pos own]

#print axioms repairOnly
end Itinerary
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
