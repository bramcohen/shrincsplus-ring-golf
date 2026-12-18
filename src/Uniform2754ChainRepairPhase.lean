import Uniform2754ChainRepairStage
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Timing
variable {u : ℕ} {i : Fin n} {ys : OrderedOffers n} {b : Bucket n}

def phase (A D : Finset (Fin n)) (ys : OrderedOffers n) (i : Fin n) :=
  if i∈A ∪ marksOf ys.1 then 28 else if i∈D ∪ marksOf ys.2 then 32 else 36

def firstPart (B : ℕ) (k : Fin 3) (x : Ticket) (b : Bucket n) :=
  if B=28 then Wide.Repair.direct k b x 28 else ∅

theorem agrees {q z : ℕ} (fit : viable q z B k x b ys) (h : whenPaid k B x b ys i u) :
    stage B ys i u = phase (firstPart B k x b) (Wide.Repair.direct k b x 32) ys i := by
  have in28 : i∈firstPart B k x b ∪ marksOf ys.1 ↔ B=28 ∧ i∈paidHere k x b 28 ys.1 := by
    by_cases a : B=28
    · rw [firstPart,if_pos a,and_iff_right a];rfl
    have c := fit.2
    rw [if_neg a] at c
    simp [firstPart,c,a,marksOf]
  unfold phase stage
  rw [whenPaid] at h
  split at h
  · rename_i d
    rw [if_pos (in28.mpr d),if_pos (show B=28 ∧ (i∈marksOf ys.1 ∨ u<32) from
      ⟨d.1,(hereStage h).2⟩)]
  rename_i prior
  have absent (l : 32≤u) : ¬(B=28 ∧ (i∈marksOf ys.1 ∨ u<32)) := by
    rintro ⟨a,m|m⟩
    · exact prior ⟨a,mem_union.mpr (Or.inr m)⟩
    omega
  rw [if_neg (mt in28.mp prior)]
  change _ = if i∈paidHere k x b 32 ys.2 then 32 else 36
  split at h
  · rename_i d
    rw [if_neg (absent (hereStage h).1),if_pos (hereStage h).2,if_pos d]
  rename_i d
  have l : 36≤u := h.1
  have nm : i∉marksOf ys.2 := fun w => d (mem_union.mpr (Or.inr w))
  rw [if_neg (absent (by omega)),if_neg (not_or.mpr ⟨nm,not_lt.mpr l⟩),if_neg d]
#print axioms agrees
end Timing
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

