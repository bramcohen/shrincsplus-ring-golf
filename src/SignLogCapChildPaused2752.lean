import SignLogCapChildSeekRow2752
import SignLogCapChildFinishDeep2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "One recursive extension". -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site (ChildReady ControlMemory)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (Held ExtensionMemory)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout (bump)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Heap (Placed endAt)
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen decoded)
open OwnerMatched (request)

open Lazy (ScanData ScanSuffix count AtRow siteHeight Batch sameTag SavedIndex)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
open Heap (rowModulus)
open TopSeek (word)

variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

open ShrincsGolfCandidate.Match (disc)
open Uniform2752.GiveUp.LogRows.Orders (stopStep emitHalfStep)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (joinHeader joinValue)
variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

open Uniform2752.GiveUp.LogRows.Orders (emitHalfStep_zero le_disc_emitHalfStep)
variable {lists : Nat → List RowLabel}

def rowTag (h : Height) (j : Nat) := rowModulus (moduli h) 1 j

def Paused (h : Height) (lists : Nat → List RowLabel) (v : Nat → Nat → RowLabel)
    (s : MachineState) (c : Nat → Nat) (j : Nat) : Prop :=
  (c j = 0 ∧ word s (framePtr j) 24 = 0 ∧ word s (framePtr j) 28 = 0 ∧
    c (2*j) = 0 ∧ c (2*j+1) = 0) ∨
  (0 < c j ∧ ∃ n k x zs, SavedIndex (childLayout h) s j n k ∧
    c (drawIndex j n) = n/2+1 ∧ c (peerIndex j n) = count n ∧
    emitHalfStep (sameTag (rowTag h j)) (lists (2*j)) (lists (2*j+1)) (c j) = n+1 ∧
    ScanSuffix v j n k x zs ∧
    (c j < (lists j).length →
      Batch (rowTag h j) (lists (2*j)) (lists (2*j+1)) (c j) n x zs))

theorem Ready.paused (a : Ready h s t) (lo : 2 ≤ j) (hi : j < h.count) :
    Paused h lists v t (fun _ => 0) j := by
  obtain ⟨step,cur⟩ := a.emptyCursor (i := j) (by omega) (by omega)
  exact .inl ⟨rfl,step,cur,rfl,rfl⟩

theorem Paused.save (lo : 2 ≤ j) (saved : SavedIndex (childLayout h) s j n k)
    (draw : c (drawIndex j n) = n/2+1) (other : c (peerIndex j n) = count n)
    (half : emitHalfStep (sameTag (rowTag h j)) (lists (2*j)) (lists (2*j+1)) (c j+1) = n+1)
    (suffix : ScanSuffix v j n k x zs)
    (next : c j+1 < (lists j).length →
      Batch (rowTag h j) (lists (2*j)) (lists (2*j+1)) (c j+1) n x zs) :
    Paused h lists v s (bump c j) j := by
  have one : drawIndex j n ≠ j := by unfold drawIndex; omega
  have two : peerIndex j n ≠ j := by unfold peerIndex; omega
  right
  refine ⟨by simp [bump],n,k,x,zs,saved,?_,?_,?_,suffix,?_⟩
  · simpa only [bump,if_neg one,Nat.add_zero] using draw
  · simpa only [bump,if_neg two,Nat.add_zero] using other
  · simpa [bump] using half
  · simpa [bump] using next

theorem Paused.move (a : Paused h lists v s c j) {c' : Nat → Nat}
    (same : t.getMem (framePtr j+24) = s.getMem (framePtr j+24))
    (node : c' j = c j) (left : c' (2*j) = c (2*j)) (right : c' (2*j+1) = c (2*j+1)) :
    Paused h lists v t c' j := by
  have words (q : Nat) (hq : q = 24 ∨ q = 28) :
      word t (framePtr j) q = word s (framePtr j) q := by
    have align : alignToDword (BitVec.ofNat 64 q) = 24 := by rcases hq with rfl|rfl <;> rfl
    rw [word,word,align,same]
  rcases a with ⟨zero,step,cur,d,e⟩|⟨pos,n,k,x,zs,saved,d,e,half,suffix,next⟩
  · exact .inl ⟨node.trans zero,(words 24 (by decide)).trans step,(words 28 (by decide)).trans cur,
      left.trans d,right.trans e⟩
  · have child (i : Nat) (hi : 2*j ≤ i) (hj : i < 2*j+2) : c' i = c i := by
      rcases show i = 2*j ∨ i = 2*j+1 by omega with rfl|rfl <;> assumption
    right
    refine ⟨by omega,n,k,x,zs,⟨?_,(words 28 (by decide)).trans saved.cursor⟩,
      (child _ (by unfold drawIndex; omega) (by unfold drawIndex; omega)).trans d,
      (child _ (by unfold peerIndex; omega) (by unfold peerIndex; omega)).trans e,?_,suffix,?_⟩
    · rw [words 24 (by decide),saved.step]
    · rw [node,half]
    · rw [node]; exact next

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
