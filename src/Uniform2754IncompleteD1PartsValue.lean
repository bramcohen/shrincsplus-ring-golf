import Uniform2754IncompleteD1PackedPartsCheck
import Uniform2754IncompleteD1SliceValue

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem partValue {r : Row} {w b c : ℕ} {p : SlicePart} (last : 4 ≤ r.last)
    (ok : partOK r w b c p = true) (z : ℕ × ℕ) :
    dateValue 0 w (unrestricted rankPrice r z (r.last-3)) (partRows r c p) ≤
      (partPayment z p : ℚ) := by
  simp only [partOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  have le := runRowsLe z (by omega) ok.1.1
  have phase : runPhase r (r.last-3) = 0 := by unfold runPhase; split <;> omega
  rw [phase] at le
  rw [partPayment,←ok.2,binWordEq _ _ ok.1.2]
  exact le.trans (binValue _ _ _)

theorem partsValue {r : Row} {w b c : ℕ} {ps : List SlicePart} (last : 4 ≤ r.last)
    (ok : partsOK r w b c ps = true) (z : ℕ × ℕ) :
    dateValue 0 w (unrestricted rankPrice r z (r.last-3)) (sliceRows r c) ≤
      ((ps.map (partPayment z)).sum : ℕ) := by
  rw [←partRowsEq ok,dateValue]
  simp only [partsOK,Bool.and_eq_true] at ok
  have ready := ok.2
  clear ok
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.all_cons,Bool.and_eq_true] at ready
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,Nat.cast_add]
    exact add_le_add (partValue last ready.1 z) (ih ready.2)

theorem partsFit {r : Row} {w b c : ℕ} {ps : List SlicePart} (last : 4 ≤ r.last)
    (ok : partsOK r w b c ps = true) (i : ℕ) (hi : i ≤ r.lanes) :
    seedMass r c i < 2^w := by
  simp only [partsOK,Bool.and_eq_true,beq_iff_eq] at ok
  have mem : i ∈ ps.flatMap Prod.fst := by
    rw [ok.1,List.mem_range]
    omega
  obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp mem
  have ready := List.all_eq_true.mp ok.2 p hp
  simp only [partOK,Bool.and_eq_true] at ready
  refine runEntryFit last ready.1.1 ?_
  intro x hx
  exact List.mem_flatMap.mpr ⟨i,hm,hx⟩

#print axioms partsValue
#print axioms partsFit
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
