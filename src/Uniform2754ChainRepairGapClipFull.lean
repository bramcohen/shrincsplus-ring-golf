import Uniform2754ChainRepairGapClipBypass
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

namespace Single
variable {n u b : ℕ} {g : Fin n → Status} {p : Pick (Fin n)}

theorem atLast {s : Status} {l : Role} {f : Bits 4} {z : Choice}
    (h : z∈offers s u b f l) : admits 3 z := by
  have plain : ∀ z ∈ rootRuns.map Choice.plain,
      z.shape=.dark ∨ (z.shape.first≤3 ∧ ((z.shape.atSlot 3).live=true ∨ z.shape.finalBit≤3+1)) := by decide +kernel
  have other : ∀ t : Fin 5,∀ z ∈ exits t.val,
      z.shape=.dark ∨ (z.shape.first≤3 ∧ ((z.shape.atSlot 3).live=true ∨ z.shape.finalBit≤3+1)) := by decide +kernel
  have fixed : ∀ i : Fin 4,∀ a o,∀ z ∈ Choice.reserved i.val o a,
      z.shape=.dark ∨ (z.shape.first≤3 ∧ ((z.shape.atSlot 3).live=true ∨ z.shape.finalBit≤3+1)) := by decide +kernel
  cases l with
  | none =>
    rw [offers,menu] at h
    split at h
    · exact plain z h
    exact other ⟨starts u b,by unfold starts;split_ifs <;> decide⟩ z h
  | some l =>
    rw [offers] at h
    split at h
    · contradiction
    exact fixed l.1 (f l.1) l.2 z h

theorem lumpFull {m : Mask} {l : Labeling m (Fin n)} {f : Bits 4}
    (x : Choices g u b f (role l)) :
    lump b 3 g p (picked x) = rawProd g p (picked x) false := by
  refine prod_congr rfl fun j _ => ?_
  have e : admits 3 (picked x j) := atLast (s:=g j) (l:=role l j) (f:=f) (u:=u) (b:=b) (List.get_mem ..)
  simp [shortRaw,raw,Masks.ind,e,show 4*b+4-(4*b+3+1)=0 by omega]

theorem blockSum {m : Mask} {f : Bits 4}
    (h : weight g u b p ≠ 0) (r : Restrict b g) :
    tallyProduct u b n (atAge b g 0).card (load p) m f 3 (fun _ => 1) =
      ∑ l : Labeling m (Fin n),∑ i : Choices g u b f (role l), rawProd g p (picked i) false := by
  rw [unroll f 3 _ h r]
  simp only [prod_const_one,mul_one,lumpFull]
#print axioms blockSum
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
