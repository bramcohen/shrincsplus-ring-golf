import SignLogCapChildSpent2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Local time and reserve". -/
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

def capacityCost (leaves : Nat) (cap : Nat → Nat) (i : Nat) :=
  800*cap i + (if i < leaves then 4*(cap (2*i)*cap (2*i+1)) else 2000*cap i) +
    (if 4 ≤ i then 7*((cap i)*(cap i-1)/2) else 0)

theorem pausedLimit (a : Paused h lists v s c i) :
    tested h s i ≤ c (2*i)*c (2*i+1) := by
  rcases a with ⟨_,step,cur,_⟩ | ⟨_,n,k,x,zs,saved,drawn,peer,_,suffix,_⟩
  · rw [tested_zero (n := 0) (by rw [step]; rfl) cur]
    exact Nat.zero_le _
  have sum : tested h s i ≤ n/2 * count n + k := by
    simp only [tested,saved.step,saved.cursor,Signer.OwnerTip.w,BitVec.toNat_ofNat,completedBatches]
    have bound := Nat.mod_le ((childLayout h).slot (peerIndex i n) k) (2^64)
    unfold Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout.slot at bound ⊢
    omega
  have both : c (drawIndex i n)*c (peerIndex i n) = c (2*i)*c (2*i+1) := by
    unfold drawIndex peerIndex
    rcases show n%2 = 0 ∨ n%2 = 1 by omega with eq|eq
    · simp [eq]
    · simp [eq,Nat.mul_comm]
  rw [← both,drawn,peer,Nat.add_mul,Nat.one_mul]
  exact sum.trans (Nat.add_le_add_left suffix.seen _)

theorem chargeLimit (wait : Waiting h lists v (fun _ => True) s c)
    (cap : ∀ j, 2 ≤ j → j < 2*h.count → c j ≤ (childLayout h).cap j)
    (lo : 2 ≤ i) (hi : i < 2*h.count) :
    costAt h s c i ≤ capacityCost h.count (childLayout h).cap i := by
  have bound := cap i lo hi
  unfold costAt capacityCost
  refine Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ bound) ?_) ?_
  · split
    · have tests := pausedLimit (wait i lo (by omega) trivial)
      exact Nat.mul_le_mul_left _ (tests.trans (Nat.mul_le_mul
        (cap _ (by omega) (by omega)) (cap _ (by omega) (by omega))))
    · exact Nat.mul_le_mul_left _ bound
  · split
    · rw [← Nat.choose_two_right]
      exact Nat.mul_le_mul_left _ (Nat.choose_le_choose 2 bound)
    · exact le_rfl

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
