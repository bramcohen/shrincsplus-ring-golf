import SignLogA5ReserveRank2752

/-! See SignLogA5Reserve2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Uniform2752.Digest (Place)
open Attached.Route (height)
open Stores.Owner.LogRows (OffCursor)
open Stores.Owner.Heap (width)
open TopSeek (word)

variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}


namespace Reserve
variable {f g c : ℕ → ℕ} {m d : ℕ}
open Stores.Owner.Lazy (source peer count)
open Stores.Owner.Heap (Waiting)
variable {A : ℕ → ℕ} {L : Finset (Slot h)} {r B : ℕ}

def ScanBalance (A c : ℕ → ℕ) (L : Finset (Slot h)) (s : MachineState) (j n k B : ℕ) :=
  B + owed A s j = rank A c L s j + suffix n k

theorem freshBalance (A c : ℕ → ℕ) (L : Finset (Slot h)) (n : ℕ)
    (zero : word s (framePtr j) 28 = 0) :
    ScanBalance A c L s j n 0 (rank A c L s j + suffix n 0) := by
  rw [ScanBalance,idle A zero,Nat.add_zero]

theorem pausedBalance (l : Layout h A c s) (lo : 1 < j) (hi : j < h.count)
    (draw : Drawn c j n) (seen : k ≤ count n) (a : Paused A s j n k)
    (L : Finset (Slot h)) : ScanBalance A c L s j n k (rank A c L s j) := by
  rw [ScanBalance,paused l lo hi draw seen a]

theorem ScanBalance.after (pay : ScanBalance A c L s j n k B) (a : Update s u j 0)
    (lo : 1 < j) (hi : j < h.count) :
    B + owed A u j = rank A c L u j + suffix n k := by
  have delta := savedChange a lo.le hi A
  unfold ScanBalance rank at pay
  rw [rank,fundsSame a]
  omega

theorem ScanBalance.empty (pay : ScanBalance A c L s j n k B)
    (lo : 1 < j) (hi : j < h.count) (a : Update s u j 0)
    (zero : word u (framePtr j) 28 = 0) :
    rank A c L u j + (28 + Deep.price n k none) ≤ B := by
  have eq := pay.after a lo hi
  rw [idle A zero,suffix] at eq
  rw [Deep.price]
  omega

theorem ScanBalance.hit (pay : ScanBalance A c L s j n k B)
    (lo : 1 < j) (hi : j < h.count) (a : Update s u j 0)
    (l : Layout h A c u) (draw : Drawn c j n)
    (row : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Row u j n (k+r+1)) (ptr : word u (framePtr j) 28 = Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.partner u j n (k+r+1)) :
    (rank A c L u j - 40) + (28 + Deep.price n k (some r)) ≤ B := by
  have eq := pay.after a lo hi
  have seen := row.seen
  have cost := floor A c L u j
  rw [paused l lo hi draw seen (pauseRow l hi draw row ptr),suffix,suffix] at eq
  rw [Deep.price]
  omega

theorem sameOwed (l : Layout h A c s) (next : Layout h A (bump c j 1) u)
    (lo : 1 < j) (hi : j < h.count) (draw : Drawn c j n)
    (a : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Row s j n k) (ptr : word s (framePtr j) 28 = Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.partner s j n k)
    (b : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Row u j n k) (saved : word u (framePtr j) 28 = Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.partner u j n k) :
    owed A u j = owed A s j := by
  have d := drawnBump lo draw
  rw [paused l lo hi draw a.seen (pauseRow l hi draw a ptr),
    paused next lo hi d b.seen (pauseRow next hi d b saved)]

#print axioms freshBalance
#print axioms pausedBalance
#print axioms ScanBalance.after
#print axioms ScanBalance.empty
#print axioms ScanBalance.hit
#print axioms sameOwed
end Reserve
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
