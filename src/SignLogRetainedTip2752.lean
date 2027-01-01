import SignLogRetainedFirst2752
import SignLogA5RecordBounds2752

/-! See SignLogRetainedTip2752.md. -/
noncomputable section
namespace Alias29.U2752.LogHeap.Logical.Traverse
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
variable {l : Layer} {I : Inputs} {H G K : Heap} {s : MachineState} {h : Hash}
  {Offer : Heap → MachineState → Prop} {Inv : Heap → Ledger → Prop} {L : Ledger}
  {j k li ri : ℕ} {c : Config}
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (packCell mergeWords StoredTag)
open LowerFrames (count)
open Alias29.U2752.Signer.Scan
variable {t : MachineState} {a : Word} {tag : BitVec 32}
open Attached (lower)
open Attached.Route (Picked depth row)
open Uniform2752.Digest (Place)
variable {p : Place} {pairs : Lower.Pairs}
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (wireIndex)

theorem walkLeaf (p : Place) (l : Layer) :
    LowerFrames.leafIndex l (walk l (row p l) 0) = row p l := by
  have a : p.1.val < 512 := p.1.isLt
  have b : p.2.1.val < 992 := p.2.1.isLt
  have c : p.2.2.1.val < 512 := p.2.2.1.isLt
  cases l <;> simp only [LowerFrames.leafIndex,LowerFrames.cut,LowerFrames.count,
    LowerFrames.choose,walk,row,lower,Lower.depth,Lower.route,Lower.byLayer,pow_zero,Nat.div_one]
    <;> split_ifs <;> omega

theorem Archive.tipRead (arc : Archive l I h K) (real : Realizes l I K s) (view : View s t)
    (slot : Slot l K j a) (hj : count l / 2 ≤ j) :
    ∃ H b, H.active = j ∧ TipAt l I H b ∧ (Lower.nonce t a).toNat = H.top.recs.length ∧
      packCell t a = Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.high l (tipAnswerH l I h H) ++ (tipAnswerH l I h H).extractLsb' 0 64 := by
  obtain ⟨lo,hi,k,hk,rfl⟩ := slot
  obtain ⟨H,b,rfl,_,_,⟨tip,eq⟩|⟨u,v,m,_⟩⟩ := arc _ _ hk
  · obtain ⟨value,kids⟩ := readSlot real view lo hi hk
    rw [eq] at value kids
    have nonce := congrArg Prod.fst kids
    change Lower.nonce t _ = ((LowerFrames.w H.top.recs.length).truncate 32).zeroExtend 64 at nonce
    have room := tip.room
    rw [tip_capacity tip.tip tip.here.active.2] at room
    have cap : Wire.leafNonceR (wireIndex l) ≤ 8 := by cases l <;> decide
    refine ⟨H,b,rfl,tip,?_,value⟩
    rw [nonce,BitVec.zeroExtend_eq_setWidth,BitVec.toNat_setWidth_of_le (by decide),
      LowerFrames.w,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : H.top.recs.length < 2^64),
      Nat.mod_eq_of_lt (by omega : H.top.recs.length < 2^32)]
  · exact (Nat.not_lt_of_le hj m.join).elim

theorem Archive.selectTip (arc : Archive l I h K) (hit : RootHit l I K s)
    (view : View s t) (pick : Picked p l pairs t) :
    let a := Lower.chosen (lower l) (row p l) 0 pairs
    ∃ H b, tipLeaf l H = row p l ∧ TipAt l I H b ∧ (Lower.nonce t a).toNat = H.top.recs.length ∧
      packCell t a = Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.high l (tipAnswerH l I h H) ++ (tipAnswerH l I h H).extractLsb' 0 64 := by
  have slot := (arc.level hit view pick (Nat.zero_le _)).selected (Nat.zero_le _)
  obtain ⟨H,b,act,tip,nonce,value⟩ := arc.tipRead hit.real view slot (walk_tip l (routeBound p l)).1
  exact ⟨H,b,by rw [tipLeaf,act,walkLeaf],tip,nonce,value⟩

#print axioms walkLeaf
#print axioms Archive.tipRead
#print axioms Archive.selectTip
end Alias29.U2752.LogHeap.Logical.Traverse
end
