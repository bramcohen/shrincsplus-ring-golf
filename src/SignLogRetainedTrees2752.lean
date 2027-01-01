import SignLogRetainedHeader2752

/-! See SignLogRetainedHeader2752.md. -/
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

theorem StageReturn.treeNumberEq (stage : StageReturn x d l before out)
    (r : Retained x d w z s i) :
    (Verifier.DrawEntry.tree r.a (wireIndex l)).toNat = treeNumber x.p l := by
  have packed : Verifier.DrawEntry.tree r.a (wireIndex l) =
      d.getMem 4320 >>> Attached.Route.shift l := by
    unfold Verifier.DrawEntry.tree Verifier.RingDigits.positions
    rw [stage.req.coords.packed,r.place]
    cases l <;> rfl
  rw [packed,BitVec.toNat_ushiftRight,packed_pos stage.req.coords,Nat.shiftRight_eq_div_pow]
  have := x.p.1.isLt
  have := x.p.2.1.isLt
  have := x.p.2.2.1.isLt
  cases l <;> simp only [treeNumber,Keys.pos,Attached.Route.shift] <;> omega

theorem orderCells (s : MachineState) (p : Word × Word) (v : Word) (j : ℕ)
    (hj : j < 64) :
    Verifier.Last.ordered (v >>> j)
      (packCell s (if v &&& HT3.word (2^j) = 0 then p.1 else p.2))
      (BitVec.ofNat 128 (readSibling s (if v &&& HT3.word (2^j) = 0 then p.2 else p.1))) =
        (packCell s p.1,packCell s p.2) := by
  rw [pack_read,Verifier.Last.ordered]
  by_cases e : v &&& HT3.word (2^j) = 0
  · simp only [if_pos e,if_pos ((mask_zero v j hj).mp e)]
  · simp only [if_neg e,if_neg (mt (mask_zero v j hj).mpr e)]

theorem Retained.routeWord (r : Retained x d w z s i) (l : Layer) :
    Verifier.PathBudget.leafIndex (wireIndex l) (leafWord r.a (wireIndex l)) =
      HT3.word (Lower.route (lower l) (Attached.Route.row x.p l)) := by
  cases l with
  | ht0 => exact r.directionZero
  | ht1 => exact r.directionOne
  | ht2 => exact r.directionTwo

theorem repeatDepth (p : Place) (l : Layer) :
    repeats (profile p) (wireIndex l).succ + 1 = depth p l := by
  have eq : depth p l = PathWire.count (profile p) (lower l) := by
    cases l with
    | ht0 => exact PathWire.lower_count p .ht0
    | ht1 => exact PathWire.lower_count p .ht1
    | ht2 => exact PathWire.lower_count p .ht2
  rw [eq]
  exact (show ∀ k : Fin 4, repeats k (wireIndex l).succ + 1 = PathWire.count k (lower l)
    by cases l <;> decide +kernel) _

theorem StageReturn.merge (stage : StageReturn x d l before out)
    (r : Retained x d w z s i) {pairs : Lower.Pairs} (pick : Picked x.p l pairs out)
    (hm : m < repeats (profileIndex r.a) (wireIndex l).succ) :
    let q := wireIndex l
    let f := fun j => packCell out (Lower.chosen (lower l) (Attached.Route.row x.p l) (j+1) pairs)
    let opposite := readSibling out (Lower.sibling (lower l) (Attached.Route.row x.p l) (m+1) pairs)
    f (m+1) = PathMerge.parent (x.h (TopHash.packet
      (Verifier.PathFold.words (treeKind q) (Verifier.DrawEntry.tree r.a q)
        (r.dirAt q >>> m) (BitVec.ofNat 64 (shallow (profileIndex r.a) q+1) + BitVec.ofNat 64 m)
        (Verifier.Last.ordered (r.dirAt q >>> m) (f m) (BitVec.ofNat 128 opposite))))) := by
  obtain ⟨I,G,_,_,_,_,_,tree,arc,_,v,hit,view⟩ := stage.archive
  have same : I.tree = Verifier.DrawEntry.tree r.a (wireIndex l) :=
    BitVec.eq_of_toNat_eq (tree.trans (stage.treeNumberEq r).symm)
  rw [r.idx] at hm
  have lim : m+2 ≤ depth x.p l := by rw [← repeatDepth]; omega
  have small : m+1 < 64 := by
    have base : Alias29.U2752.LogHeap.Logical.Traverse.maxDepth l ≤ 9 := by cases l <;> decide
    have := maxDepth_eq x.p l
    omega
  have step := arc.selectedParent hit view pick (show m+1 < depth x.p l from lim)
  have ord := orderCells out (pairs (m+1)) (HT3.word (Lower.route (lower l) (Attached.Route.row x.p l)))
    (m+1) small
  rw [← stepDirection] at ord
  rw [walkHeader l x.p m lim,same,← ord,mergeFold] at step
  try dsimp only
  rw [Retained.dirAt,r.routeWord,r.idx]
  exact step

theorem KeptHead.lowerTree (head : KeptHead r) (l : Layer) :
    let q := wireIndex l
    TreeMade r q.succ (r.nodes q.succ) (treeKind q) (Verifier.DrawEntry.tree r.a q)
      (r.dirAt q) (BitVec.ofNat 64 (shallow (profileIndex r.a) q + 1)) := by
  intro m hm
  cases l with
  | ht0 => exact head.stages.zero.merge r head.stages.pickZero hm
  | ht1 => exact head.stages.one.merge r head.stages.pickOne hm
  | ht2 => exact head.stages.two.merge r head.stages.pickTwo hm

theorem KeptHead.allTrees (head : KeptHead r)
    (last : TreeMade r 4 (r.nodes 4) (treeKind 3) (Verifier.DrawEntry.tree r.a 3)
      (r.dirAt 3) (BitVec.ofNat 64 (shallow (profileIndex r.a) 3 + 1))) :
    ∀ q : Fin 4, TreeMade r q.succ (r.nodes q.succ) (treeKind q) (Verifier.DrawEntry.tree r.a q)
      (r.dirAt q) (BitVec.ofNat 64 (shallow (profileIndex r.a) q + 1)) := by
  apply HeadTrail.four
  · exact head.lowerTree .ht0
  · exact head.lowerTree .ht1
  · exact head.lowerTree .ht2
  · exact last

#print axioms StageReturn.treeNumberEq
#print axioms orderCells
#print axioms Retained.routeWord
#print axioms repeatDepth
#print axioms StageReturn.merge
#print axioms KeptHead.lowerTree
#print axioms KeptHead.allTrees
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
