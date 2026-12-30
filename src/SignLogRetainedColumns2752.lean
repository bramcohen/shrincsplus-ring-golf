import SignLogRetainedReadField2752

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
open Verifier (LayerFields Plain PairsEnd Absorb)
open LowerLeaf (markAddr slot)
variable {v : Draw.Entry (wireIndex l).val}

theorem lowerWidth (l : Layer) (j : Fin ((layer (wireIndex l).val).plain + 9)) :
    (layer (wireIndex l).val).widths j = rounds l + 1 := by
  rw [geometry.2.2 _ (wireIndex l).isLt j]
  cases l <;> simp [wireIndex,rounds,LowerLeaf.width]

theorem DrawRead.lowerStart (got : DrawRead r (wireIndex l) (r.pair (wireIndex l)) v)
    (j : Fin ((layer (wireIndex l).val).plain + 9)) :
    (layer (wireIndex l).val).start v.word j = rounds l - v.word j ∧
    rounds l - (rounds l - v.word j) = v.word j := by
  have small := (Draw.readback (wireIndex l).isLt got.decoded).2.2.1.1 j
  unfold Uniform2753.CountScreen.Row.start
  rw [lowerWidth] at small ⊢
  omega

theorem KeptHead.lowerColumns (head : KeptHead r)
    (f : Front x d w y u z a b) (k : Held a b s t) (low : r.lowerTables Y)
    (got : DrawRead r (wireIndex l) (r.pair (wireIndex l)) v) :
    Columns x.h r.a r.wire (wireIndex l) v (Y (wireIndex l)) := by
  constructor
  · intro j hj
    let c := (⟨j,hj⟩ : Fin _).castAdd 9
    obtain ⟨X,cell,run⟩ := head.plainRuns low hj (Nat.sub_le (rounds l) (v.word c))
    have field := head.fieldEq f k got c cell
    obtain ⟨start,len⟩ := got.lowerStart c
    rw [len] at run
    rw [Plain.start,Plain.digit,dif_pos hj,dif_pos hj,r.lowerMark l (by omega)]
    change PlainRun x.h (r.addressAt l j) ((layer (wireIndex l).val).start v.word c)
      (v.word c) (BitVec.ofNat 129 (readField r l c.val)) (Y (wireIndex l) j)
    rw [start,field]
    exact run
  · intro i
    let c := Fin.natAdd (layer (wireIndex l).val).plain i
    obtain ⟨X,cell,run⟩ := head.foldRuns low i (Nat.sub_le (rounds l) (v.word c))
    have field := head.fieldEq f k got c cell
    obtain ⟨start,len⟩ := got.lowerStart c
    rw [len] at run
    rw [r.lowerTip l i]
    change Filled x.h (wireIndex l) i (Y (wireIndex l)) (foldAddr (r.addressAt l c.val))
      ((layer (wireIndex l).val).start v.word c) (v.word c)
      (BitVec.ofNat 129 (readField r l c.val)) (Y (wireIndex l) c.val)
    rw [start,field]
    exact run

theorem KeptHead.allColumns (head : KeptHead r)
    (f : Front x d w y u z a b) (k : Held a b s t) (low : r.lowerTables Y)
    (top : ∀ v, DrawRead r 3 (r.pair 3) v → Columns x.h r.a r.wire 3 v (Y 3)) :
    ∀ l v, DrawRead r l (r.pair l) v → Columns x.h r.a r.wire l v (Y l) := by
  apply HeadTrail.four
  · exact fun _ h => head.lowerColumns (l := .ht0) f k low h
  · exact fun _ h => head.lowerColumns (l := .ht1) f k low h
  · exact fun _ h => head.lowerColumns (l := .ht2) f k low h
  · exact top

#print axioms lowerWidth
#print axioms DrawRead.lowerStart
#print axioms KeptHead.lowerColumns
#print axioms KeptHead.allColumns
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
