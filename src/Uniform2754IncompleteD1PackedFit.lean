import Uniform2754IncompleteD1PackedSeed
import Uniform2754IncompleteD1PackedRun

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (guardIff)
set_option Elab.async false

theorem runEntryFit {r : Row} {w b c i : ℕ} {xs : List PackedRow} (last : 4 ≤ r.last)
    (ok : runReady r w b (r.last-3) xs = true)
    (included : ∀ p ∈ seedEntry r c i, p ∈ xs) : seedMass r c i < 2^w := by
  rw [show r.last-3 = r.last-4+1 by omega,runReady,Bool.and_eq_true] at ok
  have ready := ok.1
  rw [show r.last-(r.last-4) = 4 by omega] at ready
  simp only [dateReady,Bool.and_eq_true,decide_eq_true_eq] at ready
  obtain ⟨⟨⟨pad,_⟩,rows⟩,_⟩ := ready
  by_cases zero : seedMass r c i = 0
  · rw [zero]; positivity
  let p : PackedRow := ⟨jumpOut r c i,0,seedMass r c i⟩
  have mem : p ∈ xs := included p (by simp [seedEntry,zero,p])
  have valid := List.all_eq_true.mp rows p mem
  simp only [PackedRow.ready,Bool.and_eq_true] at valid
  have good := valid.2
  have fit := ((guardIff (by omega : 0 < w) (by omega : b ≤ w)).mp good).1
  change seedMass r c i < 2^(1*w) at fit
  rwa [one_mul] at fit

theorem seedFit {r : Row} {w b : ℕ} (last : 4 ≤ r.last)
    (ok : runReady r w b (r.last-3) (seedRows r) = true) :
    ∀ c ≤ r.lanes, ∀ i ≤ r.lanes, seedMass r c i < 2^w := by
  intro c hc i hi
  refine runEntryFit last ok ?_
  intro p hp
  refine List.mem_flatMap.mpr ⟨c,List.mem_range.mpr (Nat.lt_succ_of_le hc),?_⟩
  exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le hi),hp⟩

#print axioms seedFit
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
