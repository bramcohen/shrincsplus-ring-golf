import SignLogA5ReserveMatch2752
import SignLogRetainedBucket2752

/-! See SignLogA5Induction2752.md. -/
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

open Stores.Owner.Heap (Active)
open Alias29.U2752.LogCap.OwnerPass (slots credit)
open Reserve (rank suffix)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {x : Paid} {a b : MachineState}
  {B M : ℕ}

structure Both (x : Paid) (A c : ℕ → ℕ) (L : Finset (Slot h)) (s t : MachineState) : Prop where
  origins : Origins x h A c L s
  ok : Sound A c L s t
  ctx : Context h x.p s t
  dir : Directory A c s t
  heads : HeadRoom s
  left : Active h s c
  right : Active h t c
  space : Spacing h s
  other : Spacing h t
  ctrl : Control x s
  ctrl' : Control x t
  twins : t.getReg .x26 = s.getReg .x26
  more : Stores.OwnerOffer.count s ≠ 0

structure Seeking (x : Paid) (A c : ℕ → ℕ) (L : Finset (Slot h))
    (s t : MachineState) (j : ℕ) : Prop where
  both : Both x A c L s t
  lo : 1 ≤ j
  hi : j < 2*h.count
  pc : s.pc = h.seek
  pc' : t.pc = h.seek
  ptr : s.getReg .x4 = framePtr j
  ptr' : t.getReg .x4 = framePtr j
  spine : Spine h c s t j
  rest : Resting h A c s t 0

structure NewRow (x : Paid) (A c : ℕ → ℕ) (L : Finset (Slot h))
    (s t : MachineState) (j n : ℕ) : Prop where
  both : Both x A c L s t
  deep : 1 < j
  hi : j < h.count
  room : endAt s j < limitAt s j
  draw : Drawn c j n
  zero : word s (framePtr j) 28 = 0
  zero' : word t (framePtr j) 28 = 0
  left : Deep.Ready h s j n
  right : Deep.Ready h t j n
  spine : Spine h c s t j
  rest : Resting h A c s t j

/-- Remaining compression credit at a live Owner search boundary. -/
def blockAllowance (c : ℕ → ℕ) (L : Finset (Slot h)) (s : MachineState) : ℕ :=
  Reserve.slotCredit h s c + Cache.blockCredit L + slots s

theorem blockAllowance_append (inv : Inventory h s c) (lo : 1 ≤ j) (hi : j < 2*h.count)
    (room : endAt s j < limitAt s j) (update : Update s u j 1)
    {K : Finset (Slot h)} {fills : ℕ} (cache : Cache.blockCredit K + fills = Cache.blockCredit L)
    (offers : slots u = slots s) :
    blockAllowance (bump c j 1) K u + (fills+1) = blockAllowance c L s := by
  have debit := Reserve.slotCredit_debit inv lo hi room update
  unfold blockAllowance
  omega

inductive Boundary (x : Paid) (h : Height) (s t : MachineState) : ℕ → Prop where
  | seek {A c : ℕ → ℕ} {L : Finset (Slot h)} {j : ℕ} (atNode : Seeking x A c L s t j) :
      Boundary x h s t (rank A c L s j)
  | fresh {A c : ℕ → ℕ} {L : Finset (Slot h)} {j n : ℕ} (row : NewRow x A c L s t j n) :
      Boundary x h s t (rank A c L s j + suffix n 0)

theorem blockAllowance_keep (update : Update s u j n) (offers : slots u = slots s) :
    blockAllowance c L u = blockAllowance c L s := by
  rw [blockAllowance,blockAllowance,Reserve.slotCredit_same update,offers]

inductive BlockBoundary (x : Paid) (h : Height) (s t : MachineState) : ℕ → ℕ → Prop where
  | seek {A c : ℕ → ℕ} {L : Finset (Slot h)} {j : ℕ} (atNode : Seeking x A c L s t j) :
      BlockBoundary x h s t (rank A c L s j) (blockAllowance c L s)
  | fresh {A c : ℕ → ℕ} {L : Finset (Slot h)} {j n : ℕ} (row : NewRow x A c L s t j n) :
      BlockBoundary x h s t (rank A c L s j + suffix n 0) (blockAllowance c L s)

def BlockSmaller (x : Paid) (h : Height) (a b : MachineState) (B : ℕ) : Prop :=
  ∀ {s t M C}, M < B → Held a b s t → BlockBoundary x h s t M C →
    OwnerBlockRun (SuccessAt x a b) x.h x.p s C

def Within (x : Paid) (a b s t : MachineState) (B : ℕ) :=
  pairBudgetFor (SuccessAt x a b) x.h x.p s t (B+40*slots s+credit s) (B+40*slots s+credit t)

def Smaller (x : Paid) (h : Height) (a b : MachineState) (B : ℕ) :=
  ∀ {s t M}, M < B → Held a b s t → Boundary x h s t M → Within x a b s t M

theorem Within.mono (cost : Within x a b s t M) (le : M ≤ B) : Within x a b s t B := by
  unfold Within at *
  exact cost.weaken (by omega) (by omega)

theorem Within.prepend (tail : Within x a b u v M) (walk : OwnerWalk x.h x.p s t u v n)
    (price : M+n ≤ B) : Within x a b s t B := by
  have same : slots u = slots s := congrArg BitVec.toNat walk.left.quiet.number
  unfold Within at *
  exact (walk.prepend tail).weaken (by omega) (by omega)

theorem Smaller.walk (ih : Smaller x h a b B) (held : Held a b s t)
    (go : OwnerWalk x.h x.p s t u v n) (next : Boundary x h u v M)
    (cost : M+n ≤ B) (pos : 0 < n) : Within x a b s t B :=
  (ih (by omega : M < B) (go.held held) next).prepend go cost

#print axioms Within.mono
#print axioms Within.prepend
#print axioms Smaller.walk
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
