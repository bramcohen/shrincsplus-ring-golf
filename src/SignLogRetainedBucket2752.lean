import SignLogA5LinkCommit2752
import SignLogRetainedOwner2752

/-! See SignLogRetainedBucket2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr Lazy)
open Stores.Owner.Heap (bump beginAt endAt limitAt)
open Signer.OwnerTip (w read small)
open WordMem
variable {h : Height} {s t u : MachineState} {A c d f : ℕ → ℕ}
  {j i k b : ℕ} {B : (ℕ → ℕ) → MachineState → ℕ → ℕ → Prop}
open Reload
open Alias29.U2752.LogHeads.Scan (scratch)
variable {x : Paid} {l r v y z : MachineState} {L : Finset (Cache.Slot h)}
  {q ptr : Word} {xs ys : List Word}

theorem Origins.reach (o : Origins x h A c L l) (a : Evidence A c L l r ys)
    (path : Reach x h c q l r ys s t xs) : Origins x h A c L s := by
  induction path with
  | start => exact o
  | next before st scan left right gl gr ih =>
    obtain ⟨f,g⟩ := scan.out.off st.left.caller.scan.root
    have lay := (a.reach before).book.left
    exact (ih.same lay (unchangedOff f) (copyOff f)).same (lay.off f scan.frames.left) (unchangedAnswer left) (copyAnswer left)

theorem Origins.offer (o : Origins x h A c L s) (lay : Layout h A c s)
    (st : BucketState h c s t (ptr::xs) q)
    (scan : RootScan x.h x.p h c s t u v (ptr::xs) q) :
    Origins x h A c L (atOffer h u) := by
  obtain ⟨f,g⟩ := scan.out.off st.left.caller.scan.root
  exact (o.same lay (unchangedOff f) (copyOff f)).same (lay.off f scan.frames.left) (fun _ _ => rfl) ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩

theorem Origins.advance (o : Origins x h A c L s) (lay : Layout h A c s)
    (st : BucketState h c s t [] q) (scan : RootScan x.h x.p h c s t u v [] q)
    (moved : Moved h c u v y z) : Origins x h A c L y := by
  obtain ⟨f,g⟩ := scan.out.off st.left.caller.scan.root
  have node : u.getReg .x4 = 0x101040 :=
    (scan.out.left.regs .x4 (by unfold scratch; decide)).trans st.left.caller.scan.root
  exact (o.same lay (unchangedOff f) (copyOff f)).same (lay.off f scan.frames.left)
    (unchangedOff (advanced node moved.left).1) (copyOff (advanced node moved.left).1)

#print axioms Origins.reach
#print axioms Origins.offer
#print axioms Origins.advance
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
end
