import SignLogCapAtScan2752
import SignLogCapLowerSweep2752
import SignLogCapOwnerSweep2752

/-! See docs/reduction/SignLogCapResumed2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (Again parent)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {z : Site} {s t u : MachineState} {ps : List Word} {d : Word} {p : Place}
    {x y : RowLabel} {xs : List RowLabel} {b : Bool} {h : Hash}

theorem owner_back {l : OwnerOffer.Tree} {reply : BitVec 256}
    (zero : u.getReg .x7 = 0) (done : OwnerOffer.Callback.Done l u t reply)
    (resume : OwnerOffer.Callback.Resume l u t) : Back (.owner l) u t := by
  refine ⟨?_,congrArg OwnerOffer.Snapshot.node done.snapshot,
    congrArg OwnerOffer.Snapshot.root done.snapshot,congrArg OwnerOffer.Snapshot.pass done.snapshot,
    congrArg OwnerOffer.Snapshot.twins done.snapshot,?_⟩
  · rw [resume.pc,if_pos (show (OwnerOffer.regs u).pass = 0 from zero)]
    cases l <;> rfl
  · intro w hw
    change 0x100070 ≤ w.toNat at hw
    apply done.frame
    · unfold OwnerOffer.Callback.Away OwnerOffer.Outside
      refine ⟨by omega,by omega,by omega,?_⟩
      rintro rfl
      exact absurd hw (by decide)
    · rintro rfl
      exact absurd hw (by decide)

theorem lower_back {l : Layer} (zero : u.getReg .x7 = 0) (resume : Again h l u t) :
    Back (.lower l) u t := by
  refine ⟨?_,congrArg UpperOffer.Snapshot.node resume.done.snapshot,
    congrArg UpperOffer.Snapshot.root resume.done.snapshot,congrArg UpperOffer.Snapshot.pass resume.done.snapshot,
    congrArg UpperOffer.Snapshot.twins resume.done.snapshot,?_⟩
  · rw [resume.next.pc,if_pos (show (UpperOffer.regs u).pass = 0 from zero)]
    cases l <;> rfl
  · intro w hw
    change 0x92000 ≤ w.toNat ∧ (w.toNat < 0xb2010 ∨ 0xb2070 ≤ w.toNat) at hw
    apply resume.done.frame
    · unfold UpperOffer.Callback.Away UpperOffer.Outside UpperOffer.Callback.Unchanged
      refine ⟨by omega,by omega,by omega,?_⟩
      rintro rfl
      exact absurd hw (by decide)
    · rintro rfl
      exact absurd hw (by decide)

theorem AtScan.owner {l : OwnerOffer.Tree} {c : Fin (newCT 0)} {reply : BitVec 256}
    (a : AtScan (.owner l) s b y ps d (x::xs)) (f : OwnerFrame l p c s ps)
    (go : Routed (.owner l) s u b y x ps d xs) (done : OwnerOffer.Callback.Done l u t reply)
    (resume : OwnerOffer.Callback.Resume l u t) :
    Zone (.owner l) t ∧ Live (.owner l) t b y ps.tail d xs :=
  a.resume go (owner_back ((go.regs .x7 (by decide)).trans a.row.lazy) done resume)
    (go.after_owner f done)

theorem AtScan.lower {l : Layer} {c : Fin (newCT (parent l).idx)}
    (a : AtScan (.lower l) s b y ps d (x::xs)) (f : LowerFrame l p c s ps)
    (go : Routed (.lower l) s u b y x ps d xs) (resume : Again h l u t) :
    Zone (.lower l) t ∧ Live (.lower l) t b y ps.tail d xs :=
  a.resume go (lower_back ((go.regs .x7 (by decide)).trans a.row.lazy) resume)
    (go.after_lower f resume)

end Alias29.U2752.LogHeads.Bucket.Site
