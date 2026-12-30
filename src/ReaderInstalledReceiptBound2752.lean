import ReaderInstalledReceiptIndex2752

/-! Specialize R9aPayment to the logged first seek. See ReaderInstalledProducer2752 §41. -/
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

def LinkedReceipts (x : Paid) (s t : MachineState) (B : ℕ) :=
  receiptBudget x.h x.p (LinkedSelection x) s t (B+40*slots s+credit s) (B+40*slots s+credit t)

def LinkedSmallerReceipts (x : Paid) (h : Height) (a b : MachineState) (B : ℕ) :=
  ∀ {s t M}, M < B → Held a b s t → Boundary x h s t M → LinkedReceipts x s t M

theorem LinkedReceipts.mono (a : LinkedReceipts x s t M) (le : M ≤ B) : LinkedReceipts x s t B := by
  unfold LinkedReceipts at *
  exact a.weaken (by omega) (by omega)

#print axioms LinkedReceipts.mono


theorem LinkedReceipts.prepend (tail : LinkedReceipts x u v M) (walk : OwnerWalk x.h x.p s t u v n)
    (price : M+n ≤ B) : LinkedReceipts x s t B := by
  have same : slots u = slots s := congrArg BitVec.toNat walk.left.quiet.number
  unfold LinkedReceipts at *
  exact (walk.prependReceipt tail).weaken (by omega) (by omega)

#print axioms LinkedReceipts.prepend


theorem LinkedSmallerReceipts.walk (ih : LinkedSmallerReceipts x h a b B) (held : Held a b s t)
    (go : OwnerWalk x.h x.p s t u v n) (next : Boundary x h u v M)
    (cost : M+n ≤ B) (pos : 0 < n) : LinkedReceipts x s t B :=
  (ih (by omega : M < B) (go.held held) next).prepend go cost

#print axioms LinkedSmallerReceipts.walk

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

def LinkedReceiptProgress (x : Paid) (h : Height) (a b : MachineState) :=
  ∀ {s t B}, LinkedSmallerReceipts x h a b B → Held a b s t → Boundary x h s t B → LinkedReceipts x s t B

theorem LinkedReceiptProgress.run (p : LinkedReceiptProgress x h a b) (B : ℕ) :
    ∀ {s t}, Held a b s t → Boundary x h s t B → LinkedReceipts x s t B := by
  induction B using Nat.strong_induction_on with
  | h B ih =>
    intro s t held state
    exact p (by intro i j M lt keep next; exact ih M lt keep next) held state

#print axioms LinkedReceiptProgress.run


theorem linkedInitialReceipts (f : Front x d w target y z a b)
    (rows : OrdinaryRows x a) (p : LinkedReceiptProgress x (height x.p) a b) :
    receiptBudget x.h x.p (LinkedSelection x) a b 666311421 (CYCLE_LIMIT - 33688580) := by
  have path := p.run _ f.held (.seek (startSeek f rows))
  have limit := Reserve.initialRank f.pair.first f.vacant.1 (beginAt a)
  unfold LinkedReceipts at path
  rw [f.fresh.1.amount.1,f.fresh.1.amount.2.2,f.fresh.2.amount.2.2] at path
  have large : 666311421 ≤ CYCLE_LIMIT - 33688580 := by decide
  exact path.weaken (by omega) (by omega)

#print axioms linkedInitialReceipts

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
