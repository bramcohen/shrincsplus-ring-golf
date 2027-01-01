import SignLogRetainedDigits2752

/-! See SignLogRetainedDigits2752.md. -/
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
open Attached.Route.LowerCall (parent Safe Preserved)
open Stores.UpperOffer.Callback (drawn_iff)
open LowerLeaf (markAddr slot)
variable {v : Draw.Entry (wireIndex l).val}

theorem MarkRead.value {X : PairWrite.Node} (read : MarkRead l s j X) :
    (OwnerCodec.bytes (Reveal.lowerValue s (markAddr l j))).toNat = X.toNat := by
  have eq := FoldRound.Represents.value read
  simp only [OwnerCodec.bytes,Reveal.lowerValue]
  rw [Stores.OwnerOffer.Batch.Prefix.words_limbs]
  unfold Verifier.Combine.limbs
  omega

theorem KeptHead.fieldEq (head : KeptHead r)
    (f : Front x d w y u z a b) (k : Held a b s t)
    (got : DrawRead r (wireIndex l) (r.pair (wireIndex l)) v)
    (j : Fin ((layer (wireIndex l).val).plain + 9)) {X : PairWrite.Node}
    (read : MarkRead l (r.callback l) (slot l j.val (rounds l - v.word j)) X) :
    BitVec.ofNat 129 (readField r l j.val) = X := by
  have hd : j.val < chains l := by
    have hj := j.isLt
    rw [lowerPlain] at hj
    exact hj
  have keep := head.carry f k l
  have moved : MarkRead l (r.revealAt l) (slot l j.val (rounds l - v.word j)) X := by
    apply read.move
    intro off ho
    apply keep
    all_goals
      rw [LowerLeaf.mark_nat l (LowerLeaf.slot_lt hd (Nat.sub_le _ _)) off ho,
        show LowerLeaf.bufferBase l = LowerLeaf.buf l from rfl]
      omega
  rw [head.markSource f k got j,moved.value,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem lowerIndex (l : Layer) (hj : j < (layer (wireIndex l).val).plain + 9) :
    Alias29.U2752.Verifier.LayerFields.index (wireIndex l) j < 131 ∧
    2 + Alias29.U2752.Verifier.LayerFields.index (wireIndex l) j = Alias29.U2752.Verifier.Plain.first (wireIndex l) + j := by
  have geo : ∀ l : Layer, 2 ≤ Alias29.U2752.Verifier.Plain.first (wireIndex l) ∧
      Alias29.U2752.Verifier.Plain.first (wireIndex l) + (layer (wireIndex l).val).plain + 9 ≤ 133 := by
    intro m
    cases m <;> decide
  have lim := geo l
  unfold Alias29.U2752.Verifier.LayerFields.index
  omega

theorem Retained.lowerMark (r : Retained x d w z s i) (l : Layer)
    (hj : j < (layer (wireIndex l).val).plain + 9) :
    Alias29.U2752.Verifier.LayerFields.marks r.wire (wireIndex l) j = BitVec.ofNat 129 (readField r l j) := by
  obtain ⟨small,eq⟩ := lowerIndex l hj
  rw [Alias29.U2752.Verifier.LayerFields.marks,dif_pos small,r.markField,eq] <;> rfl

theorem Retained.lowerTip (r : Retained x d w z s i) (l : Layer) (c : Fin 9) :
    Alias29.U2752.Verifier.PairsEnd.tip r.wire (wireIndex l) c = readField r l (Alias29.U2752.Verifier.Absorb.index (wireIndex l) c.val) := by
  have hj : Alias29.U2752.Verifier.Absorb.index (wireIndex l) c.val < (layer (wireIndex l).val).plain + 9 := by
    unfold Alias29.U2752.Verifier.Absorb.index
    omega
  obtain ⟨small,eq⟩ := lowerIndex l hj
  dsimp only [Alias29.U2752.Verifier.PairsEnd.tip]
  rw [dif_pos small,r.markField,eq] <;> rfl

#print axioms MarkRead.value
#print axioms KeptHead.fieldEq
#print axioms lowerIndex
#print axioms Retained.lowerMark
#print axioms Retained.lowerTip
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
