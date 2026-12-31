import SignLogA5TipReturn2752

/-! See SignLogA5Induction2752.md. -/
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

theorem Seeking.run (atNode : Seeking x A c L s t j) (f : Front x d w target y z a b)
    (launch : Launch x d w) (init : nextBank .ht0 x.v) (eq : h = height x.p)
    (held : Held a b s t) (ih : Smaller x h a b (rank A c L s j)) :
    Within x a b s t (rank A c L s j) := by
  have lo := atNode.lo
  have size : 3 < h.count := by cases h <;> decide
  by_cases room : j = 1 ∨ endAt s j < limitAt s j
  · by_cases inner : j < h.count
    · cases atNode.rest j lo inner (by omega) with
      | idle l r => exact atNode.descend inner room l r ih held
      | paused deep draw seen l r =>
        exact atNode.paused inner room deep draw seen l r held ih (handleMatch f launch init eq ih)
    · exact atNode.tip (by omega) (by omega) f held ih
  · exact atNode.full eq (by omega) (by omega)

theorem progress (f : Front x d w target y z a b) (launch : Launch x d w)
    (init : nextBank .ht0 x.v) (eq : h = height x.p) : Progress x h a b := by
  intro s t B ih held atCut
  cases atCut with
  | seek node => exact Seeking.run node f launch init eq held ih
  | fresh row => exact NewRow.run row held ih (handleMatch f launch init eq ih)

theorem pairedSeeksHit (f : Front x d w target y z a b) (rows : OrdinaryRows x a) (launch : Launch x d w)
    (init : nextBank .ht0 x.v) :
    pairBudgetFor (SuccessAt x a b) x.h x.p a b 666311421 (CYCLE_LIMIT - 33688580) :=
  initialBudget f rows (progress f launch init rfl)

theorem pairedSeeks (f : Front x d w target y z a b) (rows : OrdinaryRows x a) (launch : Launch x d w)
    (init : nextBank .ht0 x.v) :
    pairBudget x.h x.p a b 666311421 (CYCLE_LIMIT - 33688580) := by
  obtain ⟨s,t,i,j,left,right,alt⟩ := pairedSeeksHit f rows launch init
  refine ⟨s,t,i,j,left,right,?_⟩
  rcases alt with ⟨good,other,cost,room⟩ | miss
  · exact .inl ⟨good.1,other,cost,room⟩
  · exact .inr miss

#print axioms pairedSeeksHit
#print axioms Seeking.run
#print axioms progress
#print axioms pairedSeeks
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
