import SignLogA5ReserveScan2752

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

theorem chargeMatch (l : Layout h A c s) (next : Layout h A (bump c j 1) u)
    (lo : 1 < j) (hi : j < h.count) (draw : Drawn c j n)
    (a : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Row s j n k) (ptr : word s (framePtr j) 28 = Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.partner s j n k)
    (b : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Row u j n k) (cur : word u (framePtr j) 28 = Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.partner u j n k)
    (room : endAt s j < limitAt s j) (move : Update s u j 1) (L : Finset (Slot h)) :
    rank A (bump c j 1) L u i + price j (c j) ≤ rank A c L s j + 108 := by
  have paid := fundsDebit l.inv lo.le (by omega) room move
  have keep := savedChange move lo.le hi A
  rw [sameOwed l next lo hi draw a ptr b cur] at keep
  have := descentBound i
  unfold rank
  omega

theorem chargeDeep (l : Layout h A c s) (next : Layout h A (bump c j 1) u)
    (deep : 4 ≤ j) (hi : j < h.count) (draw : Drawn c j n)
    (a : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Row s j n k) (ptr : word s (framePtr j) 28 = Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.partner s j n k)
    (b : Returned h A c s u j n k) (room : endAt s j < limitAt s j)
    (wait : Waiting s c i m) (src : j = source i m) (L : Finset (Slot h)) :
    rank A (bump c j 1) L u i + suffix m 0 + (7*c j+55) ≤ rank A c L s j - 40 := by
  have cost := chargeMatch (i := i) l next (by omega) hi draw a ptr b.row b.saved room b.update L
  rw [price,if_neg (by omega)] at cost
  have := supplyCost wait src
  omega

theorem chargeIndexed (l : Layout h A c s) (next : Layout h A (bump c j 1) u)
    (child : j = 2 ∨ j = 3) (draw : Drawn c j n)
    (a : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Row s j n k) (ptr : word s (framePtr j) 28 = Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.partner s j n k)
    (out : IndexedRow h A c s u j n k) (room : endAt s j < limitAt s j)
    (L : Finset (Slot h)) :
    rank A (bump c j 1) L u 1 + 33 ≤ rank A c L s j - 40 - 2613 := by
  have size : 3 < h.count := by cases h <;> decide
  have cost := chargeMatch (i := 1) l next (by omega) (by omega) draw a ptr out.row out.saved room out.update L
  rw [price,if_pos (by omega)] at cost
  omega

#print axioms chargeMatch
#print axioms chargeDeep
#print axioms chargeIndexed
end Reserve
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
