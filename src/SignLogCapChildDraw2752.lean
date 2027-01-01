import SignLogCapChildExtension2752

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

variable {D : Nat → Prop} {u : MachineState} {b d : Nat → Nat}
open Uniform2752.GiveUp.LogRows.Orders (emitHalfStep_le)

structure Visiting (l : OwnerOffer.Tree) (h : Height) (g : Hash) (entry : MachineState)
    (lists : Nat → List RowLabel) (v : Nat → Nat → RowLabel) (D : Nat → Prop)
    (j : Nat) (s t : MachineState) (c : Nat → Nat) (n k : Nat)
    (x : RowLabel) (zs : List RowLabel) : Prop where
  run : Running h g entry lists v (suspend D j) s c
  here : Reached l h lists v s t c j n k x zs
  tests : tested h s j = completedBatches n + k

def Children (l : OwnerOffer.Tree) (h : Height) (g : Hash) (entry : MachineState)
    (lists : Nat → List RowLabel) (v : Nat → Nat → RowLabel) (j : Nat) :=
  ∀ i, 2*j ≤ i → i < 2*j+2 → Request l h g entry lists v i

theorem drawLive (batch : Batch (rowTag h j) (lists (2*j)) (lists (2*j+1)) m n x zs) :
    n/2 < (lists (drawIndex j n)).length := by
  have below := batch.active.trans_le (emitHalfStep_le _ _ _ _)
  unfold stopStep at below
  unfold drawIndex
  rcases show n%2 = 0 ∨ n%2 = 1 by omega with even|odd
  · rw [even,Nat.add_zero]; omega
  · rw [odd]; omega

theorem Children.draw (children : Children l h g entry lists v j)
    (lo : 2 ≤ j) (hi : j < h.count) (w : Demand D j)
    (run : Running h g entry lists v (suspend D j) s c)
    (pc : s.pc = l.seek) (ptr : s.getReg .x4 = framePtr (drawIndex j n))
    (step : (word s (framePtr j) 24).toNat = n) (zero : word s (framePtr j) 28 = 0)
    (draw : c (drawIndex j n) = n/2) (other : c (peerIndex j n) = count n)
    (batch : Batch (rowTag h j) (lists (2*j)) (lists (2*j+1)) (c j) n x zs)
    (suffix : ScanSuffix v j n 0 x zs) :
    ∃ t u b r, Prefix SignerLog.image g ownerStop s u r ∧
      Visiting l h g entry lists v D j t u b n 0 x zs ∧
      Progress h j s t c b ∧ b j = c j ∧ spent h s c + r + 42 ≤ spent h t b := by
  have low : 2*j ≤ drawIndex j n := by unfold drawIndex; omega
  have high : drawIndex j n < 2*j+2 := by unfold drawIndex; omega
  obtain ⟨t,b,r,path,done,cost⟩ :=
    children _ low high (w.child lo n) run pc ptr (draw.symm ▸ drawLive batch)
  have prog := done.progress
  have parent : b j = c j := prog.prior j (by omega) (by omega)
  have drawn : b (drawIndex j n) = n/2+1 := done.added.trans (congrArg (·+1) draw)
  have peer : b (peerIndex j n) = count n := by
    have ne : peerIndex j n ≠ drawIndex j n := by unfold peerIndex drawIndex; omega
    exact (prog.prior _ (by unfold peerIndex; omega) ne).trans other
  have same := prog.cursor j (by omega)
  have index : (word t (framePtr j) 24).toNat = n := by
    rw [word,show alignToDword (BitVec.ofNat 64 24) = 24 from rfl,same]
    exact step
  rw [← parent] at batch
  obtain ⟨u,back,reached⟩ := done.run.frames.returnRow lo hi done.run.root done.run.mode
    done.pc done.ptr index drawn peer suffix batch g
  refine ⟨t,u,b,_,path.trans back,⟨done.run,reached,?_⟩,prog.parent low,parent,by omega⟩
  rw [tested_same same,tested_zero step zero,Nat.add_zero]

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
