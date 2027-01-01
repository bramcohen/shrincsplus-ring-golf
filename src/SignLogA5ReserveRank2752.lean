import SignLogA5ReserveCursor2752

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
variable {A : ℕ → ℕ} {L M : Finset (Slot h)}

def descent (j : ℕ) :=
  if j < 2 then 108 else if j < 4 then 90 else if j < 8 then 72 else
  if j < 16 then 54 else if j < 32 then 36 else if j < 64 then 18 else 0

theorem descentBound (j : ℕ) : descent j ≤ 108 := by
  unfold descent
  repeat' first | split | decide

theorem descentStep (lo : 1 ≤ j) (hi : j < h.count) (n : ℕ) :
    descent (source j n) + 18 = descent j := by
  have := width h
  unfold descent source
  repeat' first | omega | split

def rank (A c : ℕ → ℕ) (L : Finset (Slot h)) (s : MachineState) (j : ℕ) :=
  funds h s c + saved h A s + descent j + Cache.credit L + 84845

theorem floor (A c : ℕ → ℕ) (L : Finset (Slot h)) (s : MachineState) (j : ℕ) :
    84845 ≤ rank A c L s j := Nat.le_add_left _ _

theorem rankSame (a : Update s t 1 0) (A c : ℕ → ℕ) (L : Finset (Slot h)) (j : ℕ) :
    rank A c L t j = rank A c L s j := by
  rw [rank,rank,fundsSame a,savedRoot a]

theorem rankDescend (a : Update s t 1 0) (lo : 1 ≤ j) (hi : j < h.count)
    (A c : ℕ → ℕ) (L : Finset (Slot h)) (n : ℕ) :
    rank A c L t (source j n) + (Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.tests j+12) ≤ rank A c L s j := by
  rw [rankSame a]
  have := descentStep lo hi n
  unfold rank Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.tests
  split <;> omega

theorem initialRank (start : SearchStart h s t) (vac : Vacant h t) (A : ℕ → ℕ) :
    rank A (fun _ => 0) (∅ : Finset (Slot h)) t 1 + 40*1150000 ≤ 430570489 := by
  have cost := initial start
  have clear := savedZero h A (s := t) (fun i lo hi => (vac.waiting i lo hi).cursor)
  have cache : Cache.credit (∅ : Finset (Slot h)) = 267*4480 := by simp [Cache.credit]
  rw [rank,clear,cache]
  have := descentBound 1
  omega

theorem supplyCost (a : Waiting s c i n) (src : j = source i n) :
    suffix n 0 ≤ 54+4*c j := by
  rw [src,a.fromCount]
  unfold suffix count
  omega

theorem rankTip (lo : h.count ≤ j) (hi : j < 2*h.count)
    (inv : Inventory h s c) (room : endAt s j < limitAt s j)
    (a : Waiting s c i n) (src : j = source i n) (move : Update s t j 1)
    (cost : m + Cache.credit M ≤ 264 + 7*c j + Cache.credit L) (A : ℕ → ℕ) :
    rank A (bump c j 1) M t i + suffix n 0 + (6+m) ≤ rank A c L s j := by
  have size : 3 < h.count := by cases h <;> decide
  have paid := fundsDebit inv (by omega) hi room move
  rw [price,if_neg (by omega)] at paid
  have := supplyCost a src
  have := descentBound i
  unfold rank
  rw [savedLeaf move lo]
  omega

#print axioms descentBound
#print axioms descentStep
#print axioms floor
#print axioms rankSame
#print axioms rankDescend
#print axioms initialRank
#print axioms supplyCost
#print axioms rankTip
end Reserve
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
