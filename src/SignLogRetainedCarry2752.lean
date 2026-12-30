import SignLogRetainedRuns2752

/-! See SignLogRetainedCarry2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open PathWire (profile observed)
open PathWire.Selected (Offer Opp Tail)
open Stores.OwnerOffer (query)
open Stores.OwnerOffer.Callback (Done)
open Uniform2752.Digest (Accepted pick layout good)
open Uniform2752.GiveUp.Phys.LogCapPrefix
open Verifier.Descriptors (profileIndex)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
attribute [local irreducible] msg Alias29.Contest.SaltWire.index
open Attached.Route (HeadFrame HeadTrail OwnerInputs)
open PathWire (Span)
open Alias29.Images.FieldTree (Node InMerkle)
open Verifier.Reference.Selected (leafWord)
variable {x : Paid} {d w u z a b s t i : MachineState} {y : ℕ}
open Verifier.PathBudget (width start repeats handoff leafIndex treeKind shallow)
open Verifier.Reference.Selected (Rows Table rowPair payloadAt Columns tipPacket Edges Joined)
open Keygen.RootPackets (Pair)
open Attached.Route.HeadTrail (targetState labels)
open Uniform2752.CountScreen hiding row
open Stores.UpperOffer (Tree)
open Stores.UpperOffer.Callback (Completed Back)
variable {r : Retained x d w z s i}
open Attached (Layer lower)
open Attached.Route (Picked depth row)
open Uniform2752.Digest (Place)
open Alias29.U2752.LogHeap.Logical.Traverse (treeNumber stepDirection walkHeader maxDepth_eq)
variable {before out : MachineState} {l : Layer} {m : ℕ}
open LowerLeaf (chains rounds)
open Verifier.Reference.Selected (PlainRun Filled)
variable {ys : PairWrite.Ends} {j k : ℕ} {Y : Fin 4 → PairWrite.Ends}
open LowerLeaf.All (Buffer)

theorem carryBuffer (first : Buffer l s t) (next : Buffer l t u) : Buffer l s u :=
  fun q lo hi => (next q lo hi).trans (first q lo hi)

theorem highFrame.buffer (f : highFrame s t) (l : Layer) : Buffer l s t :=
  BankFrame.buffer (s := s) (t := t) (fun q lo _ => f q lo) l

theorem Builder.otherBuffer {qs : List Query} {h : Hash} {m : Layer}
    (build : Builder h l s t qs) (ne : m ≠ l) : Buffer m s t := by
  obtain ⟨u,lead,built⟩ := build.cut
  obtain ⟨v,base,rfl⟩ := built.origin
  have first : highFrame s u := by
    intro q hq
    apply lead.mem <;> rintro rfl <;> exact absurd hq (by decide)
  exact carryBuffer (first.buffer m) (show Buffer m u (SignerLog.Leaf.relink (u.getReg .x1) v)
    from base.other m ne)

theorem StageReturn.otherBuffer {m : Layer} (stage : StageReturn x d l before out)
    (ne : m ≠ l) : Buffer m before out := by
  obtain ⟨_,_,_,_,build,_,keep,_⟩ := stage.archive
  exact carryBuffer (build.otherBuffer ne) (keep m)

def Retained.revealAt (r : Retained x d w z s i) : Layer → MachineState
  | .ht0 => s
  | .ht1 => r.pr.zero.first
  | .ht2 => r.pr.one.first

theorem KeptHead.carry (head : KeptHead r) (f : Front x d w y u z a b)
    (k : Held a b s t) (l : Layer) : Buffer l (r.callback l) (r.revealAt l) := by
  cases l with
  | ht0 =>
    have start := head.zeroHigh.buffer .ht0
    rw [r.ring] at start
    exact carryBuffer start (carryBuffer (f.throughRing.buffer .ht0) (k.lh.buffer .ht0))
  | ht1 =>
    exact carryBuffer (head.oneHigh.buffer .ht1)
      (head.stages.zero.otherBuffer (by decide))
  | ht2 =>
    exact carryBuffer (head.twoHigh.buffer .ht2)
      (head.stages.one.otherBuffer (by decide))

#print axioms Retained.revealAt

#print axioms carryBuffer
#print axioms highFrame.buffer
#print axioms Builder.otherBuffer
#print axioms StageReturn.otherBuffer
#print axioms KeptHead.carry
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
