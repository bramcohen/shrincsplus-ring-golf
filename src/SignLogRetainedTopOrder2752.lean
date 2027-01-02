import SignLogRetainedTopBands2752

/-! See SignLogRetainedTopRoute2752.md. -/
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

structure TopRun (x : Paid) (d a t : MachineState) : Prop where
  first : FirstSeek x.sk x.m x.h a
  boot : TopStart x.h (x.sk.extractLsb' 128 128) a
  walk : WalkCopy x.h a t d
  kept : Alias29.U2752.Retained.Kept a x.tree

theorem Launch.topRun (launch : Launch x d w) : ∃ a t, TopRun x d a t := by
  obtain ⟨a,t,first,boot,walk,kept⟩ := SignerLog.HT3Walk.walkCopy launch
  exact ⟨a,t,first,boot,walk,kept⟩

theorem topTurn (p : Place) (le : j ≤ HT3.top p.2.2.2.val) :
    (HT3.word (HT3.key p.2.2.2.val) >>> j).toNat % 2 = 0 ↔
      HT3.node p.2.2.2.val j % 2 = 0 := by
  have cap : HT3.top p.2.2.2.val < 64 := by unfold HT3.top; split <;> decide
  exact (mask_zero _ j (by omega)).symm.trans (HT3.bit_zero p.2.2.2.isLt le)

theorem topOrdered (D : MachineState) (p : Place) (le : j ≤ HT3.top p.2.2.2.val) :
    let n := HT3.node p.2.2.2.val (j+1)
    Verifier.Last.ordered (HT3.word (HT3.key p.2.2.2.val) >>> j)
      (savedValue D (HT3.node p.2.2.2.val j)) (savedValue D (HT3.sibling p.2.2.2.val j)) =
      (savedValue D (2*n),savedValue D (2*n+1)) := by
  dsimp only
  have step := HT3.node_split p.2.2.2.val j
  unfold HT3.left at step
  rw [Verifier.Last.ordered,topTurn p le,HT3.sibling,HT3.left]
  split
  · rw [show HT3.node p.2.2.2.val j = 2*HT3.node p.2.2.2.val (j+1) by omega]
  · rw [show HT3.node p.2.2.2.val j = 2*HT3.node p.2.2.2.val (j+1)+1 by omega]

theorem Retained.topRaw (r : Retained x d w z s i) (lt : m < topCount (profile x.p)) :
    let n := HT3.node x.p.2.2.2.val (m+2)
    rawPair r 4 (r.nodes 4) (r.dirAt 3) m =
      (savedValue d (2*n),savedValue d (2*n+1)) := by
  have len := topLength x.p
  rw [rawPair,Retained.dirAt,r.topKey,stepDirection]
  change Verifier.Last.ordered _ _ (BitVec.ofNat 128 (readSibling d
    (HT3.ptr (HT3.sibling x.p.2.2.2.val (m+1))))) = _
  rw [pack_read]
  exact topOrdered d x.p (by omega : m+1 ≤ HT3.top x.p.2.2.2.val)

theorem Retained.topChildren (r : Retained x d w z s i) :
    let n := HT3.node x.p.2.2.2.val 1
    Verifier.TreeHead.children 3 (leafWord r.a 3) (savedValue d (HT3.leaf x.p.2.2.2.val))
      (BitVec.ofNat 128 (labels r.pr 3)) = (savedValue d (2*n),savedValue d (2*n+1)) := by
  have e := topOrdered d x.p (Nat.zero_le _)
  rw [BitVec.ushiftRight_zero] at e
  rw [Verifier.TreeHead.children,r.topKey]
  change Verifier.Last.ordered _ _ (BitVec.ofNat 128 (readSibling d
    (HT3.ptr (HT3.sibling x.p.2.2.2.val 0)))) = _
  rw [pack_read]
  simpa only [HT3.node,pow_zero,Nat.div_one] using e

#print axioms Launch.topRun
#print axioms topTurn
#print axioms topOrdered
#print axioms Retained.topRaw
#print axioms Retained.topChildren
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
