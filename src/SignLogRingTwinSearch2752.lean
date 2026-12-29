import SignLogRingAfterClear2752
import SignLogRingSearch2752
import SignLogRingLegal2752

/-! Compare fixed packer inputs and owner labels on the same executions
as the charged first seeks. See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place)
open Stores.RingMeta (SameInputs SameRows)
open Attached.Route (Ring height FixedHead)
open RingRows.Twin (Legal Agree)
open RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2100000
attribute [local irreducible] RingRows.price

def SameLabels (d : ℕ) (s t : MachineState) :=
  ∀ i, i < 8*2^d → ∀ k, Row2.Lane k → Agree s t (Row2.dst .labels i+k)

structure ComparedSearch (h : Hash) (p : Place) (a : BitVec 256) (sa : Salt)
    (s t u v : MachineState) : Prop where
  left : Charge h s u (RingRows.price (height p).value.toNat 44) 32881286
  right : Charge h t v (RingRows.price (height p).value.toNat 44) 32881286
  first : SearchStart (height p) s u
  second : SearchStart (height p) t v
  rows : SameRows u v
  offer : OfferBase u v
  prepared : Prepared p a sa v
  fixed : FixedHead u v
  labels : SameLabels (height p).value.toNat u v

variable {s t u v old dec entry : MachineState} {n k d : ℕ} {sa : Salt} {p : Place} {a : BitVec 256}

theorem SameLabels.move (eq : SameLabels d s t) (hd : d ≤ 6)
    (l : KeptCopy s u) (r : KeptCopy t v) : SameLabels d u v := by
  intro i hi k lane
  have lim := Nat.pow_le_pow_right (n := 2) (by decide) hd
  have hk := lane.bounds.1
  have addr : 0x44000 ≤ (Row2.dst .labels i+k).toNat ∧
      (Row2.dst .labels i+k).toNat < 0x48000 := by
    rw [Row2.dst,Row2.word,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  exact (r.labels _ addr.1 addr.2).trans (Eq.trans (eq i hi k lane) (l.labels _ addr.1 addr.2).symm)

theorem compared_search (ring : Ring retryExtra old dec p n k s) (primed : Primed p a sa t)
    (eq : SameInputs s t) (base : OfferBase s t) (guard : t.getByte 5166 = s.getByte 5166)
    (legal : Legal (height p).value.toNat s) (salt : SaltWords sa s)
    (seed : Seeded entry old) (other : Seeded entry t) (h : Hash) :
    ∃ u v, ComparedSearch h p a sa s t u v := by
  have lo : 4 ≤ (height p).value.toNat := by cases height p <;> decide
  have hi : (height p).value.toNat ≤ 6 := by cases height p <;> decide
  have low : Seeded entry s :=
    fun x hx => (ring.extra x (.inl (.inr (.inl hx)))).trans (seed x hx)
  obtain ⟨x,y,run⟩ := RingRows.Twin.clear (d := (height p).value.toNat) (s := s) (t := t) h
    ⟨ring.pc,ring.base,congrArg BitVec.toNat ring.height,ring.parameters.caps⟩
    ⟨primed.pc,primed.stack,congrArg BitVec.toNat primed.height,primed.parameters.caps⟩
    lo hi eq guard low other legal
  obtain ⟨u,lu,fu,ku⟩ := after_clear (d := height p) h ring.parameters run.l
  obtain ⟨v,rv,fv,kv⟩ := after_clear (d := height p) h primed.parameters run.r
  obtain ⟨_,_,data⟩ := run.copied
  have fix := data.left.fixed data.right ((salt.seek run.l.storage).eq (primed.salt.seek run.r.storage))
    data.guard data.sibling
  have labels : SameLabels (height p).value.toNat x y := data.label
  refine ⟨u,v,run.left.trans lu,run.right.trans rv,fu,fv,?_,base.seek fu.ready fv.ready,
    primed.seek fv.ready fv.storage,fix.move ku.inputs kv.inputs,labels.move hi ku kv⟩
  intro i hi j hj
  rw [fv.ready.records i hi,fu.ready.records i hi,eq.byte_eq i hi j hj]

#print axioms SameLabels.move
#print axioms compared_search
end Alias29.U2752.SignerLog.Scan.TargetStages
