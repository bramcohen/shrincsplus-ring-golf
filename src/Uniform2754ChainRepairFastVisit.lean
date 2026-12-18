import Alias29FastRowsProof
import Uniform2754ChainRepairSmallMask
import Uniform2754ChainRepairGridRead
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


namespace Coins
namespace Visits
open _root_.Uniform2754.Transition (centeredMenu arrivalMenu byRuns byVisits many bucket
   uncovered started charge bucketHit StatePrice)
variable {A K U : Finset (Fin n)} {r : Fin n → Run} {i : Fin n} {f : StatePrice}

open Paths _root_.Alias29

def test0 (m : Masks.Mask) (i : Fin 4) : ℕ := if m i then 0 else 1

def packedVisit (k d R : ℕ) (m : Masks.Mask) :=
  (16*test0 m 0+8*test0 m 1+4*test0 m 2+2*test0 m 3+2*R)^k *
  (16*test0 m 0+24*test0 m 1+28*test0 m 2+30*test0 m 3+64+30*R)^d

theorem visitEval (s : Fin 16) (k d B : ℕ) :
    packedVisit k d B (bits s.val)=probe none k d (masks s) B := by
  have e (i : Fin 4) : test0 (bits s.val) i=emptyQ (masks s) i := by
    rw [←flagged]
    simp [test0,flag,emptyQ]
  rw [probe,sum_eq_single_of_mem (⟨0,by decide⟩ : Fin (samples none)) (mem_univ _)]
  · simp only [packedVisit,e,four]
  intro b _ ne
  have l : b.val<1 := b.isLt
  exact False.elim (ne (Fin.ext (by simp;omega)))

def sweep (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => sweep p n && p n

theorem sweepEq (p : ℕ → Bool) (n : ℕ) :
    sweep p n=true ↔ ∀ i<n,p i=true := by
  induction n with
  | zero => simp [sweep]
  | succ n ih =>
    rw [sweep,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨w,e⟩ i h
      by_cases g : i=n
      · exact g.symm ▸ e
      exact w _ (by omega)
    intro q
    exact ⟨fun i h => q _ (by omega),q n (by omega)⟩

def cell (R : ℕ) (blob : ℕ → ℕ) (i m : ℕ) := blob m / R^i % R
def field (R : ℕ) (blob : ℕ → ℕ) : Cells := fun i M => cell R blob i (masks.symm M).val
def subtotal (R : ℕ) (blob : ℕ → ℕ) (s i : ℕ) :=
  FastRows.acc (fun m => if subMask s m then cell R blob i m else 0) 16
theorem subtotalEq (R : ℕ) (blob : ℕ → ℕ) (s : Fin 16) (i : ℕ) :
    subtotal R blob s.val i =
    ∑ M : Set4, if masks s⊆M then field R blob i M else 0 := by
  rw [subtotal,accFast,CDF.acc_eq,←Fin.sum_univ_eq_sum_range,sumMasks]
  refine sum_congr rfl fun m _ => ?_
  simp only [field,Equiv.symm_apply_apply,subMaskOk]
#print axioms subtotalEq

end Visits
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

