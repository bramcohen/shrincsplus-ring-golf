import SignLogRetainedTriple2752

/-! See SignLogRetainedTriple2752.md. -/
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
open Alias29.U2752.LogHeap.Logical (Heap Inputs TipAt tipLeaf tipAnswerH tipWordsH tipHeaderH)
open Attached.Route.HeadTrail (nonces)
open Verifier.Leaf (Packet)
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
variable {I : Inputs} {H : Heap} {P : Packet} {Y : Fin 4 → PairWrite.Ends}

theorem TripleAt.words (tr : TripleAt I P) (a : Alias29.U2752.LogHeap.Logical.TipAt l I H s)
    (layer : P.layer = wireIndex l) (leaf : tipLeaf l H = P.leaf)
    (nonce : P.nonce.val = H.top.recs.length) (tree : I.tree = P.tree) :
    tipWordsH l I H = P.input := by
  have hd := tr.header a layer leaf nonce
  obtain ⟨x,y,_,u,v,_,b,c,_⟩ := tr
  rw [← leaf] at x y u v b c
  funext n
  match n with
  | 0 => exact hd
  | 1 =>
    change I.tree = BitVec.ofNat 64 P.tree.toNat
    rw [BitVec.ofNat_toNat,tree]
  | 2 => exact x
  | 3 => exact y
  | 4 => exact u
  | 5 => exact v
  | 6 => exact b
  | 7 => exact c
  | n+8 =>
    change (0 : Word) = Alias29.Images.FieldTree.nodesPayloadWord P.nodes (n+8-2)
    unfold Alias29.Images.FieldTree.nodesPayloadWord
    rw [List.getElem?_eq_none (by change 3 ≤ (n+8-2)/2; omega)]
    rfl

theorem repeatedLeaf (P : Packet) (a : BitVec 256) :
    Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.query (P.input 0) P.tree a = P.repeatQuery a := by
  rw [P.repeatQuery_eq]
  apply congrArg (mkQuery 1 le_rfl)
  funext j
  match j with
  | 0 =>
    rw [Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.words,Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.tag,← P.header,BitVec.add_assoc]
    rfl
  | 1 =>
    change P.tree = BitVec.ofNat 64 P.tree.toNat
    rw [BitVec.ofNat_toNat]
  | 2 | 3 | 4 | 5 => rfl
  | n+6 => simp [Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.words,Verifier.Leaf.Packet.again]

theorem leafRun (P : Packet) (h : Hash) (l : Layer) (eq : P.layer = wireIndex l) :
    evalWithAnswerFn h P.run = Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.reply l h (P.input 0) P.tree (h P.query) := by
  rw [Verifier.Leaf.Packet.run,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,
    Verifier.Leaf.Packet.next,eq]
  cases l with
  | ht0 =>
    rw [if_neg (by decide : ¬ VerifyPlan.candidate.doubled (wireIndex .ht0) = true),evalWithAnswerFn_pure]
    rfl
  | ht1 =>
    rw [if_pos (by decide : VerifyPlan.candidate.doubled (wireIndex .ht1) = true),
      evalWithAnswerFn_hQuery,← repeatedLeaf]
    rfl
  | ht2 =>
    rw [if_pos (by decide : VerifyPlan.candidate.doubled (wireIndex .ht2) = true),
      evalWithAnswerFn_hQuery,← repeatedLeaf]
    rfl

theorem TripleAt.answer (tr : TripleAt I P) (a : Alias29.U2752.LogHeap.Logical.TipAt l I H s)
    (layer : P.layer = wireIndex l) (leaf : tipLeaf l H = P.leaf)
    (nonce : P.nonce.val = H.top.recs.length) (tree : I.tree = P.tree) (h : Hash) :
    evalWithAnswerFn h P.run = tipAnswerH l I h H := by
  rw [leafRun P h l layer,tipAnswerH,tr.header a layer leaf nonce,tree,
    tr.words a layer leaf nonce tree,P.query_eq]
  rfl

theorem extractPair (x : BitVec 129) :
    x.extractLsb' 0 128 = x.extractLsb' 64 64 ++ x.extractLsb' 0 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt (x.extractLsb' 0 64).isLt,
    Nat.shiftLeft_eq]
  simp only [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
  omega

theorem tipReduction (l : Layer) (a : BitVec 256) :
    (LeafAnswer.node (wireIndex l) a).extractLsb' 0 128 = Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.high l a ++ a.extractLsb' 0 64 := by
  obtain ⟨lo,hi⟩ := LeafAnswer.parts (wireIndex l) a
  rw [extractPair,lo,hi,LeafAnswer.upper,BitVec.or_comm]
  cases l <;> rfl

#print axioms TripleAt.words
#print axioms repeatedLeaf
#print axioms leafRun
#print axioms TripleAt.answer
#print axioms extractPair
#print axioms tipReduction
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
