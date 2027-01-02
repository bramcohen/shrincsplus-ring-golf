import SignLogRetainedTrees2752

/-! See SignLogRetainedFirst2752.md. -/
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
open Alias29.U2752.LogHeap.Logical (walk walk_internal depth_route)
open Alias29.U2752.LogHeap.Logical.Traverse (hdr routeBound routeFrame)

theorem firstBits (l : Fin 4) (n z : ℕ) (hn : n < 4096) (hz : z < 32) :
    (HT3.word n <<< (16:ℕ)) ||| (HT3.word z <<< (28:ℕ)) ||| treeKind l =
      mergeHeader 2 l.val n z := by
  have small : (treeKind l).toNat < 2^16 := by rw [Verifier.TreeHead.kind_eq]; omega
  have mid : (n <<< 16) + (treeKind l).toNat < 2^28 := by rw [Nat.shiftLeft_eq]; omega
  rw [BitVec.or_comm (HT3.word n <<< (16:ℕ)),BitVec.or_assoc]
  apply BitVec.eq_of_toNat_eq
  simp only [HT3.word,BitVec.toNat_or,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show n < 2^64 by omega),Nat.mod_eq_of_lt (show z < 2^64 by omega),
    Nat.mod_eq_of_lt (show n <<< 16 < 2^64 by rw [Nat.shiftLeft_eq]; omega),
    Nat.mod_eq_of_lt (show z <<< 28 < 2^64 by rw [Nat.shiftLeft_eq]; omega)]
  rw [← Nat.shiftLeft_add_eq_or_of_lt small,← Nat.shiftLeft_add_eq_or_of_lt mid,
    Verifier.TreeHead.kind_eq,mergeHeader,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt hz,
    Nat.mod_eq_of_lt (show l.val < 16 by omega)]
  omega

theorem firstHeader (p : Place) (l : Layer) :
    hdr l (walk l (Attached.Route.row p l) 1) = mergeHeader 2 (wireIndex l).val
      ((HT3.word (Lower.route (lower l) (Attached.Route.row p l))).toNat / 2)
      (shallow (profile p) (wireIndex l)) := by
  have len : 1 ≤ depth p l := by
    unfold depth
    rcases depth_route l (routeBound p l) with ⟨d,_,_⟩|⟨d,_,_⟩ <;> omega
  have hr : Lower.route (lower l) (Attached.Route.row p l) < 1024 := by
    rcases depth_route l (routeBound p l) with ⟨_,d,_⟩|⟨_,d,_⟩ <;> omega
  have int := (walk_internal l (routeBound p l) le_rfl len).2
  obtain ⟨base,lev⟩ := routeFrame p l 1 le_rfl (by omega)
  have kind : LowerFrames.choose l (0x200 : Word) 0x1200 0x2200 = treeKind (wireIndex l) := by
    cases l <;> rfl
  have height : Alias29.U2752.LogHeap.Logical.Traverse.maxDepth l - (depth p l + 1 - 1) =
      shallow (profile p) (wireIndex l) := by rw [maxDepth_eq]; omega
  have sh : ∀ k q : Fin 4, shallow k q < 32 := by decide +kernel
  have nat : (HT3.word (Lower.route (lower l) (Attached.Route.row p l))).toNat =
      Lower.route (lower l) (Attached.Route.row p l) := by
    rw [HT3.word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [hdr,LowerFrames.header,if_pos int,base,lev,height,kind,nat]
  exact firstBits _ _ _ (by omega) (sh _ _)

def Retained.tipCell (r : Retained x d w z s i) (l : Layer) :=
  packCell (r.pr.first (lower l)) (Lower.chosen (lower l) (Attached.Route.row x.p l) 0 (r.pr.pairs (lower l)))

theorem StageReturn.firstMerge (stage : StageReturn x d l before out)
    (r : Retained x d w z s i) {pairs : Lower.Pairs} (pick : Picked x.p l pairs out) :
    let q := wireIndex l
    Verifier.TreeHead.result x.h (profileIndex r.a) q (leafWord r.a q)
      (Verifier.DrawEntry.tree r.a q)
      (packCell out (Lower.chosen (lower l) (Attached.Route.row x.p l) 0 pairs))
      (BitVec.ofNat 128 (Lower.label (lower l) (Attached.Route.row x.p l) pairs out)) =
      packCell out (Lower.chosen (lower l) (Attached.Route.row x.p l) 1 pairs) := by
  obtain ⟨I,G,_,_,_,_,_,tree,arc,_,v,hit,view⟩ := stage.archive
  have same : I.tree = Verifier.DrawEntry.tree r.a (wireIndex l) :=
    BitVec.eq_of_toNat_eq (tree.trans (stage.treeNumberEq r).symm)
  have len : 0 < depth x.p l := by
    unfold depth
    rcases depth_route l (routeBound x.p l) with ⟨d,_,_⟩|⟨d,_,_⟩ <;> omega
  have step := arc.selectedParent hit view pick len
  have ord := orderCells out (pairs 0) (HT3.word (Lower.route (lower l) (Attached.Route.row x.p l))) 0 (by decide)
  rw [BitVec.ushiftRight_zero] at ord
  rw [firstHeader,same,← ord] at step
  try dsimp only
  unfold Verifier.TreeHead.result Verifier.TreeHead.query Verifier.TreeHead.children
  rw [r.routeWord,r.idx,← mergeCircuit,BitVec.ofNat_toNat]
  exact step.symm

theorem KeptHead.firstLower (head : KeptHead r) (l : Layer) :
    let q := wireIndex l
    Verifier.TreeHead.result x.h (profileIndex r.a) q (leafWord r.a q)
      (Verifier.DrawEntry.tree r.a q) (r.tipCell l)
      (BitVec.ofNat 128 (labels r.pr q)) = r.nodes q.succ 0 := by
  cases l with
  | ht0 => exact head.stages.zero.firstMerge r head.stages.pickZero
  | ht1 => exact head.stages.one.firstMerge r head.stages.pickOne
  | ht2 => exact head.stages.two.firstMerge r head.stages.pickTwo

#print axioms Retained.tipCell

#print axioms firstBits
#print axioms firstHeader
#print axioms StageReturn.firstMerge
#print axioms KeptHead.firstLower
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
