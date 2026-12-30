import SignLogRetainedTipRead2752

/-! See SignLogRetainedTriple2752.md and SignLogRetainedLeafWord2752.md. -/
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

def TripleAt (I : Inputs) (P : Packet) : Prop :=
  I.triple P.leaf 0 = P.x.extractLsb' 0 64 ∧
  I.triple P.leaf 1 = P.x.extractLsb' 64 64 ∧
  I.triple P.leaf 2 = HT3.word (PairWrite.high P.x) ∧
  I.triple P.leaf 3 = P.y.extractLsb' 0 64 ∧
  I.triple P.leaf 4 = P.y.extractLsb' 64 64 ∧
  I.triple P.leaf 5 = HT3.word (PairWrite.high P.y) ∧
  I.triple P.leaf 6 = P.z.extractLsb' 0 64 ∧
  I.triple P.leaf 7 = P.z.extractLsb' 64 64 ∧
  I.triple P.leaf 8 = HT3.word (PairWrite.high P.z)

theorem insertField (x y k : ℕ) (lo : x < 2^k) (sum : x + y * 2^k < 2^64) :
    HT3.word x ||| (HT3.word y <<< k) = HT3.word (x + y * 2^k) := by
  have hi : y * 2^k < 2^64 := by omega
  have ys : y < 2^64 := lt_of_le_of_lt (Nat.le_mul_of_pos_right y (by positivity)) hi
  have xs : x < 2^64 := by omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.or_comm,HT3.word,HT3.word,HT3.word,BitVec.toNat_or,BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ys,
    Nat.mod_eq_of_lt xs,Nat.mod_eq_of_lt sum,Nat.shiftLeft_eq,Nat.mod_eq_of_lt hi,
    ← Nat.shiftLeft_eq,← Nat.shiftLeft_add_eq_or_of_lt lo,Nat.shiftLeft_eq,Nat.add_comm]

theorem tipBase (a : Alias29.U2752.LogHeap.Logical.TipAt l I H s) :
    LowerFrames.header l H.active (LowerFrames.origin l H.active) (LowerFrames.level l H.active) =
      HT3.word (256 + (wireIndex l).val * 2^12 + tipLeaf l H * 2^16) := by
  have base : LowerFrames.choose l (0x100 : Word) 0x1100 0x2100 =
      HT3.word (256 + (wireIndex l).val * 2^12) := by cases l <;> rfl
  have small := a.leaf_small
  rw [LowerFrames.header,if_neg (Nat.not_lt_of_le a.tip),
    LowerFrames.leaf_index a.tip a.here.active.2,base,BitVec.or_comm]
  exact insertField (256 + (wireIndex l).val * 2^12) (tipLeaf l H) 16 (by omega) (by omega)

private theorem fieldBound {x a y b : Nat} (lo : x < a) (hi : y < b) :
    x + y*a < b*a := by
  have next : x + y*a < (y+1)*a := by
    rw [Nat.succ_mul,Nat.add_comm x]
    exact Nat.add_lt_add_left lo _
  exact Nat.lt_of_lt_of_le next (Nat.mul_le_mul_right a hi)

theorem retainedLeafWord (P : Packet) (small : P.leaf < 4096) :
    HT3.word (256 + P.layer.val * 2^12 + P.leaf * 2^16) |||
      (HT3.word P.nonce.val <<< (33 : Nat)) |||
      (HT3.word (PairWrite.high P.x) <<< (40 : Nat)) |||
      (HT3.word (PairWrite.high P.y) <<< (41 : Nat)) |||
      (HT3.word (PairWrite.high P.z) <<< (42 : Nat)) = P.input 0 := by
  have high (v : PairWrite.Node) : PairWrite.high v < 2 := by
    unfold PairWrite.high
    split <;> decide
  rw [P.input_head,P.mask_eq,Verifier.Leaf.Packet.head,Nat.mod_eq_of_lt small]
  let b := 256 + P.layer.val * 2^12 + P.leaf * 2^16
  let u := b + P.nonce.val * 2^33
  let v := u + PairWrite.high P.x * 2^40
  let w := v + PairWrite.high P.y * 2^41
  have base : 256 + P.layer.val * 2^12 < 2^16 :=
    Nat.lt_trans (fieldBound (by decide : 256 < 2^12) P.layer.isLt) (by decide)
  have hb : b < 2^33 := Nat.lt_trans (fieldBound base small) (by decide)
  have hu : u < 2^40 := Nat.lt_trans (fieldBound hb P.nonce_lt) (by decide)
  have hv : v < 2^41 := fieldBound hu (high P.x)
  have hw : w < 2^42 := fieldBound hv (high P.y)
  rw [insertField b P.nonce.val 33 hb (Nat.lt_trans hu (by decide)),
    insertField u (PairWrite.high P.x) 40 hu (Nat.lt_trans hv (by decide)),
    insertField v (PairWrite.high P.y) 41 hv (Nat.lt_trans hw (by decide)),
    insertField w (PairWrite.high P.z) 42 hw
      (Nat.lt_trans (fieldBound hw (high P.z)) (by decide))]
  change HT3.word (((u + _)+_)+_) = HT3.word (u + _)
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_comm 2 (PairWrite.high P.y),
    Nat.mul_comm 4 (PairWrite.high P.z),Nat.mul_assoc (PairWrite.high P.y),
    Nat.mul_assoc (PairWrite.high P.z),← Nat.add_assoc u,← Nat.add_assoc u] <;> rfl

theorem TripleAt.header (tr : TripleAt I P) (a : Alias29.U2752.LogHeap.Logical.TipAt l I H s)
    (layer : P.layer = wireIndex l) (leaf : tipLeaf l H = P.leaf)
    (nonce : P.nonce.val = H.top.recs.length) :
    tipHeaderH l I H = P.input 0 := by
  obtain ⟨_,_,x,_,_,y,_,_,z⟩ := tr
  have f := a.leaf_small
  rw [leaf] at f
  rw [tipHeaderH,tipBase a,leaf,← layer,← nonce,x,y,z]
  exact retainedLeafWord P (Nat.lt_trans f (by decide))

#print axioms fieldBound
#print axioms retainedLeafWord
#print axioms TripleAt

#print axioms insertField
#print axioms tipBase
#print axioms TripleAt.header
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
