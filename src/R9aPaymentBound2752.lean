import R9aPaymentIndex2752

/-! Retain the caller and selection through the A5 owner traversal.
See docs/reduction/R9aPaymentSearch2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr Lazy)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
open Uniform2752.Digest (Place)
open Attached.Route (height)
open Stores.Owner.LogRows (JoinHeaders OffCursor)
open Stores.Owner.Heap (width)
open TopSeek (word)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}
open Stores.Owner.Heap (Active)
open Alias29.U2752.LogCap.OwnerPass (slots credit)
open Reserve (rank suffix)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {x : Paid} {a b : MachineState}
  {B M : ℕ}

def Receipts (x : Paid) (a b s t : MachineState) (B : ℕ) :=
  receiptBudget x.h x.p (AtPair x a b) s t (B+40*slots s+credit s) (B+40*slots s+credit t)

def SmallerReceipts (x : Paid) (h : Height) (a b : MachineState) (B : ℕ) :=
  ∀ {s t M}, M < B → Held a b s t → Boundary x h s t M → Receipts x a b s t M

theorem Receipts.mono (proof : Receipts x a b s t M) (le : M ≤ B) : Receipts x a b s t B := by
  unfold Receipts at *
  exact proof.weaken (by omega) (by omega)

#print axioms Receipts.mono


theorem Receipts.prepend (tail : Receipts x a b u v M) (walk : OwnerWalk x.h x.p s t u v n)
    (price : M+n ≤ B) : Receipts x a b s t B := by
  have same : slots u = slots s := congrArg BitVec.toNat walk.left.quiet.number
  unfold Receipts at *
  exact (walk.prependReceipt tail).weaken (by omega) (by omega)

#print axioms Receipts.prepend


theorem SmallerReceipts.walk (ih : SmallerReceipts x h a b B) (held : Held a b s t)
    (go : OwnerWalk x.h x.p s t u v n) (next : Boundary x h u v M)
    (cost : M+n ≤ B) (pos : 0 < n) : Receipts x a b s t B :=
  (ih (by omega : M < B) (go.held held) next).prepend go cost

#print axioms SmallerReceipts.walk

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr Lazy)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
open Uniform2752.Digest (Place)
open Attached.Route (height)
open Stores.Owner.LogRows (JoinHeaders OffCursor)
open Stores.Owner.Heap (width)
open TopSeek (word)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}
open Stores.Owner.Heap (Active)
open Alias29.U2752.LogCap.OwnerPass (slots credit)
open Reserve (rank suffix)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {x : Paid} {a b : MachineState}
  {B M : ℕ}
variable {d w y z : MachineState} {target : ℕ}

def ReceiptProgress (x : Paid) (h : Height) (a b : MachineState) :=
  ∀ {s t B}, SmallerReceipts x h a b B → Held a b s t → Boundary x h s t B → Receipts x a b s t B

theorem ReceiptProgress.run (p : ReceiptProgress x h a b) (B : ℕ) :
    ∀ {s t}, Held a b s t → Boundary x h s t B → Receipts x a b s t B := by
  induction B using Nat.strong_induction_on with
  | h B ih =>
    intro s t held state
    exact p (by intro i j M lt keep next; exact ih M lt keep next) held state

#print axioms ReceiptProgress.run


theorem initialReceipts (f : Front x d w target y z a b)
    (rows : OrdinaryRows x a) (p : ReceiptProgress x (height x.p) a b) :
    receiptBudget x.h x.p (AtPair x a b) a b 666311421 (CYCLE_LIMIT - 33688580) := by
  have path := p.run _ f.held (.seek (startSeek f rows))
  have limit := Reserve.initialRank f.pair.first f.vacant.1 (beginAt a)
  unfold Receipts at path
  rw [f.fresh.1.amount.1,f.fresh.1.amount.2.2,f.fresh.2.amount.2.2] at path
  have large : 666311421 ≤ CYCLE_LIMIT - 33688580 := by decide
  exact path.weaken (by omega) (by omega)

#print axioms initialReceipts

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
