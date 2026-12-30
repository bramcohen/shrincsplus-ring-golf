import SignLogRetainedTopTriple2752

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

open OracleComp
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
variable {Y : Fin 4 → PairWrite.Ends}

theorem topReduction (ans : BitVec 256) :
    (LeafAnswer.node 3 ans).extractLsb' 0 128 = PathMerge.parent ans := by
  obtain ⟨lo,hi⟩ := LeafAnswer.parts 3 ans
  rw [extractPair,lo,hi]
  rfl

theorem TopTriple.reply (tr : TopTriple a f P) (layer : P.layer = 3)
    (leaf : P.leaf = f) (bound : f < 412) (tree : P.tree = 0) (h : Hash) :
    evalWithAnswerFn h P.run = h (TopHash.packet (topWords a f (HT3.word P.nonce.val))) := by
  rw [tr.words layer leaf bound tree,Verifier.Leaf.Packet.run,evalWithAnswerFn_bind,
    evalWithAnswerFn_hQuery,Verifier.Leaf.Packet.next,layer,
    if_neg (by decide : ¬ VerifyPlan.candidate.doubled 3 = true),evalWithAnswerFn_pure]
  rfl

theorem Retained.topIndex (r : Retained x d w z s i) :
    Verifier.DrawEntry.leaf r.a 3 = x.p.2.2.2.val := by
  change (layout r.a).1.1.2.2.2.val = _
  rw [r.place]

theorem TopRun.tip (run : TopRun x d a t) (head : KeptHead r)
    (tr : TopTriple a x.p.2.2.2.val (tipPacket r.a r.wire 3 (Y 3))) :
    r.tipAt Y 3 = savedValue d (HT3.leaf x.p.2.2.2.val) := by
  have eq := tr.reply rfl r.topIndex x.p.2.2.2.isLt head.topTreeZero x.h
  have nonce : HT3.word (tipPacket r.a r.wire 3 (Y 3)).nonce.val =
      HT3.nonceValue d x.p.2.2.2.val := by
    change BitVec.ofNat 64 (r.wire.leafNonce 3).val = nonces r.pr 3
    rw [head.nonce 3,BitVec.ofNat_toNat]
  rw [Retained.tipAt,eq,topReduction,nonce,run.tipValue x.p.2.2.2.isLt]

theorem TopRun.firstWrite (run : TopRun x d a t) (head : KeptHead r)
    (tr : TopTriple a x.p.2.2.2.val (tipPacket r.a r.wire 3 (Y 3))) :
    PairWriteAt x.h (mergeHeader 2 3 ((leafIndex 3 (leafWord r.a 3)).toNat / 2)
      (shallow (profileIndex r.a) 3)) (Verifier.DrawEntry.tree r.a 3)
      (Verifier.TreeHead.children 3 (leafWord r.a 3) (r.tipAt Y 3)
        (BitVec.ofNat 128 (labels r.pr 3))) (r.nodes 4 0) := by
  rw [run.tip head tr]
  exact run.firstMerge head

#print axioms topReduction
#print axioms TopTriple.reply
#print axioms Retained.topIndex
#print axioms TopRun.tip
#print axioms TopRun.firstWrite
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
