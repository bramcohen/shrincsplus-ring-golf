import SignLogA5States2752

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

theorem startControl (start : SearchStart (height x.p) s t) : Control x t := by
  refine ⟨start.ready.seek.ctrl,start.ready.link.trans ?_⟩
  rw [← x.rootTree_eq]
  generalize height x.p = h
  cases h <;> rfl

theorem startBoth (f : Front x d w target y z a b) (rows : OrdinaryRows x a) :
    Both x (beginAt a) (fun _ => 0) (∅ : Finset (Slot (height x.p))) a b := by
  obtain ⟨l,r⟩ := f.vacant
  have cache := Cache.empty f.pair.first.ready.clear f.pair.second.ready.clear
  refine ⟨Origins.empty f rows,⟨empty f.initial.frames cache,valuesEmpty _ _ _⟩,
    ⟨descriptors f,f.menuData f.held f.pair.labels⟩,initialDirectory f.initial _,l.heads,
    l.root.ready.active,r.root.ready.active,l.spacing,r.spacing,
    startControl f.pair.first,startControl f.pair.second,
    f.pair.second.ready.seek.twin.trans f.pair.first.ready.seek.twin.symm,?_⟩
  rw [f.fresh.1.1]
  decide

theorem startSeek (f : Front x d w target y z a b) (rows : OrdinaryRows x a) :
    Seeking x (beginAt a) (fun _ => 0) (∅ : Finset (Slot (height x.p))) a b 1 := by
  obtain ⟨l,r⟩ := f.vacant
  have := width (height x.p)
  exact ⟨startBoth f rows,le_rfl,by omega,l.root.pc,r.root.pc,l.root.ptr,r.root.ptr,
    .root,initialResting l r _⟩

def Progress (x : Paid) (h : Height) (a b : MachineState) :=
  ∀ {s t B}, Smaller x h a b B → Held a b s t → Boundary x h s t B → Within x a b s t B

theorem Progress.run (p : Progress x h a b) (B : ℕ) :
    ∀ {s t}, Held a b s t → Boundary x h s t B → Within x a b s t B := by
  induction B using Nat.strong_induction_on with
  | h B ih =>
    intro s t held state
    exact p (by intro i j M lt keep next; exact ih M lt keep next) held state

theorem initialBudget (f : Front x d w target y z a b) (rows : OrdinaryRows x a)
    (p : Progress x (height x.p) a b) :
    pairBudgetFor (SuccessAt x a b) x.h x.p a b 666311421 (CYCLE_LIMIT - 33688580) := by
  have path := p.run _ f.held (.seek (startSeek f rows))
  have limit := Reserve.initialRank f.pair.first f.vacant.1 (beginAt a)
  unfold Within at path
  rw [f.fresh.1.amount.1,f.fresh.1.amount.2.2,f.fresh.2.amount.2.2] at path
  have large : 666311421 ≤ CYCLE_LIMIT - 33688580 := by decide
  exact path.weaken (by omega) (by omega)

#print axioms startControl
#print axioms startBoth
#print axioms startSeek
#print axioms Progress.run
#print axioms initialBudget
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
