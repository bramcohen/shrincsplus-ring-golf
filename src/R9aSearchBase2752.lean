import R9aSearchStates2752
import SignLogA5Base2752

/-! See R9aTraversal2752.md. -/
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
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {x : Duo} {a b : MachineState}
  {B M : ℕ}

theorem startControlAcross (start : SearchStart (height x.p) s t) : ControlAcross x t := by
  refine ⟨start.ready.seek.ctrl,start.ready.link.trans ?_⟩
  rw [← x.rootTree_eq]
  generalize height x.p = h
  cases h <;> rfl

theorem startBothAcross (f : Starting x a b) :
    BothAcross x (beginAt a) (fun _ => 0) (∅ : Finset (Slot (height x.p))) a b := by
  obtain ⟨l,r⟩ := f.run.vacant
  have cache := Cache.empty f.run.pair.first.ready.clear f.run.pair.second.ready.clear
  refine ⟨⟨empty f.run.pair.inventory.frames cache,valuesEmpty _ _ _⟩,
    f.context,initialDirectory f.run.pair.inventory _,l.heads,
    l.root.ready.active,r.root.ready.active,l.spacing,r.spacing,
    startControlAcross f.run.pair.first,startControlAcross f.run.pair.second,
    f.run.pair.second.ready.seek.twin.trans f.run.pair.first.ready.seek.twin.symm,?_⟩
  rw [f.run.pair.fresh.1.1]
  decide

theorem startSeekAcross (f : Starting x a b) :
    SeekingAcross x (beginAt a) (fun _ => 0) (∅ : Finset (Slot (height x.p))) a b 1 := by
  obtain ⟨l,r⟩ := f.run.vacant
  have := width (height x.p)
  exact ⟨startBothAcross f,le_rfl,by omega,l.root.pc,r.root.pc,l.root.ptr,r.root.ptr,
    .root,initialResting l r _⟩

def ProgressAcross (x : Duo) (h : Height) (a b : MachineState) :=
  ∀ {s t B}, SmallerAcross x h a b B → Held a b s t → BoundaryAcross x h s t B → WithinAcross x s t B

theorem ProgressAcross.run (p : ProgressAcross x h a b) (B : ℕ) :
    ∀ {s t}, Held a b s t → BoundaryAcross x h s t B → WithinAcross x s t B := by
  induction B using Nat.strong_induction_on with
  | h B ih =>
    intro s t held state
    exact p (by intro i j M lt keep next; exact ih M lt keep next) held state

theorem initialBudgetAcross (f : Starting x a b)
    (p : ProgressAcross x (height x.p) a b) :
    pairBudget x.h x.p a b 666311421 (CYCLE_LIMIT - 33688580) := by
  have path := p.run _ f.held (.seek (startSeekAcross f))
  have limit := Reserve.initialRank f.run.pair.first f.run.vacant.1 (beginAt a)
  unfold WithinAcross at path
  rw [f.run.pair.fresh.1.amount.1,f.run.pair.fresh.1.amount.2.2,f.run.pair.fresh.2.amount.2.2] at path
  have large : 666311421 ≤ CYCLE_LIMIT - 33688580 := by decide
  exact path.weaken (by omega) (by omega)

#print axioms startControlAcross
#print axioms startBothAcross
#print axioms startSeekAcross
#print axioms ProgressAcross
#print axioms ProgressAcross.run
#print axioms initialBudgetAcross
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
