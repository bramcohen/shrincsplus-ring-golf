import SignLogRetainedTopOpening2752

/-! See SignLogRetainedTopTip2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open PathWire (profile topCount)
open Uniform2752.Digest (Place layout)
open Verifier.Descriptors (profileIndex)
open Verifier.Reference.Selected (leafWord)
open Verifier.PathBudget (width start repeats leafIndex treeKind shallow cutoff)
open SignerLog.HT3Walk (WalkCopy savedValue savedHeader savedTag)
open SignerLog.HT3Clear (TopStart)
variable {x : Paid} {d w z s i a t : MachineState} {r : Retained x d w z s i}
  {p : Place} {K : Fin 4} {m j : Nat}

open Alias29.U2752.LogHeap.Logical.Traverse (stepDirection)
open Alias29.U2752.LogCap.BootProof (FirstSeek)
open Attached.Route.HeadTrail (labels)

open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog.HT3Walk (SlotEq StaticCopy frame TopOrigin savedTipValue)
open Signer.SaveTop (source)
open Verifier.Reference.Selected (tipPacket)
open Verifier.Leaf (Packet)
open Attached.Route.HeadTrail (nonces)
variable {f k : Nat} {q : Word} {v u : MachineState} {P : Packet}

theorem TopRun.tipValue (run : TopRun x d a t) (bound : f < 412) :
    savedValue d (HT3.leaf f) =
      PathMerge.parent (x.h (TopHash.packet (topWords a f (HT3.nonceValue d f)))) := by
  obtain ⟨lo,hi⟩ := HT3.leaf_bounds bound
  rw [savedValue,savedCell run.walk.saved _ (by omega) hi]
  have nonce := run.nonceWord bound
  cases run.walk.origin run.first.loaded (by omega) hi with
  | initial row slot eq =>
    have zero : f = 0 := by unfold HT3.leaf at row; split at row <;> omega
    rw [nonce,eq.links,eq.packed,slot,zero]
    change packCell a 0x4bbb50 = PathMerge.parent
      (x.h (TopHash.packet (topWords a 0 ((extractWord32 (a.getMem 0x4bbb60) 0).zeroExtend 64))))
    rw [run.first.loaded.nonce]
    exact run.opening
  | @tip v u m tip copy ptrV slot fit md wr eq =>
    have fields := copy.requestFields run.first.loaded (by omega : 1 ≤ HT3.leaf f) hi
    have base := fields.headerAt ptrV
    have triple := fields.pointer ptrV tip
    obtain ⟨idx,hdr⟩ := topTipLayout ⟨f,bound⟩
    change Alias29.U2752.HT3.Frames.leafNo (HT3.leaf f) = f at idx
    change savedHeader (HT3.leaf f) = topBase f at hdr
    rw [idx] at triple
    have key : HT3.nonceValue d f = ((TopHash.nonce v).truncate 32).zeroExtend 64 := by
      obtain ⟨p,_,pos,entry⟩ := wr
      rw [nonce,eq.links,← slot,← pos,entry.left]
    rw [← slot] at eq ⊢
    have words := topTripleWords copy run.boot bound (base.trans hdr) triple key
    rw [← words]
    exact (savedTipValue wr eq).1
  | pair inner => omega

#print axioms TopRun.tipValue
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
