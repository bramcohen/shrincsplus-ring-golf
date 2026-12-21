import Uniform2754IncompleteSideMirror
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout


theorem permuteReplay (D E : Cover.Band Spot) (S : Finset Spot) (d stop : ℤ)
    (p a : Spot → ℚ) (perm : ∀ u ∈ S, reflectSpot u ∈ S)
    (left : ∀ u ∈ S, D.left u = E.left (reflectSpot u))
    (right : ∀ u ∈ S, D.right u = E.right (reflectSpot u))
    (live : ∀ u ∈ S, D.allowed u ↔ E.allowed (reflectSpot u))
    (hp : ∀ u ∈ S, p u = a (reflectSpot u)) (n : ℕ) (l r : ℤ) :
    sideReplay D S d stop p n l r = sideReplay E S d stop a n l r := by
  induction n generalizing l r with
  | zero => simp only [sideReplay]
  | succ n ih =>
    rw [sideReplay,sideReplay]
    refine congrArg ((if r = stop then (1:ℚ) else 0) + ·) ?_
    have eq (u : Spot) (hu : u ∈ S) :
        (D.reaches d r u ∧ l < D.left u) ↔
          (E.reaches d r (reflectSpot u) ∧ l < E.left (reflectSpot u)) := by
      simp only [Cover.Band.reaches,left u hu,right u hu,live u hu]
    refine sum_bij' (fun u _ => reflectSpot u) (fun u _ => reflectSpot u)
      ?_ ?_ (fun u _ => reflect_twice u) (fun u _ => reflect_twice u) ?_
    · intro u hu
      obtain ⟨mem,h⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨perm u mem,(eq u mem).mp h⟩
    · intro u hu
      obtain ⟨mem,h⟩ := mem_filter.mp hu
      have e := eq (reflectSpot u) (perm u mem)
      rw [reflect_twice] at e
      exact mem_filter.mpr ⟨perm u mem,e.mpr h⟩
    intro u hu
    have mem := (mem_filter.mp hu).1
    rw [hp u mem,right u mem,ih]

theorem mirroredReplay (d stop : ℤ) (p a : Spot → ℚ)
    (hp : ∀ u ∈ slotsHere 1 11, p u = a (reflectSpot u)) (n : ℕ) (l r : ℤ) :
    sideReplay ((intervals.flip 2048).side stop) (slotsHere 1 11) d stop p n l r =
      sideReplay (intervals.side stop) (slotsHere 1 11) d stop a n l r := by
  refine permuteReplay _ _ _ _ _ _ _ (fun _ h => reflectedMem h) ?_ ?_ ?_ hp n l r
  · exact fun u h => (reflectedLeft u ((slotsMem u).mp h).1).symm
  · exact fun u h => (reflectedRight u ((slotsMem u).mp h).1).symm
  intro u h
  change (True ∧ 2048-intervals.left u ≤ stop) ↔
    (True ∧ intervals.right (reflectSpot u) ≤ stop)
  rw [reflectedRight u ((slotsMem u).mp h).1]

#print axioms mirroredReplay
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
