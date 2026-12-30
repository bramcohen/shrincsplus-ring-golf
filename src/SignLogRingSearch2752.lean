import SignLogMenuSeek2752

/-! The physical and normalized visits reach owner search using the
same hash and the same live row metadata. See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place)
open Stores.RingMeta (SameInputs SameRows)
open Attached.Route (Ring height)
open RingRows.LogCharge (to_clear price_bound)
open RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000
attribute [local irreducible] RingRows.price

variable {s t old dec : MachineState} {n k : ℕ} {sa : Salt} {p : Place} {a : BitVec 256}

theorem physical_search (ring : Ring retryExtra old dec p n k s) (h : Hash) :
    FixedSegment image h (SearchStart (height p) s) s 807293 45051910 := by
  have lo : 4 ≤ (height p).value.toNat := by cases height p <;> decide
  have hi : (height p).value.toNat ≤ 6 := by cases height p <;> decide
  obtain ⟨u,path,done⟩ := to_clear h ring.pc ring.base (congrArg BitVec.toNat ring.height)
    lo hi ring.parameters.caps
  obtain ⟨v,clear,ok⟩ := select_start (d := height p) h done
  obtain ⟨w,tree,out⟩ := to_search (d := height p) h ring.parameters (v := v) ⟨u,done,ok⟩
  exact (((path.trans clear).trans tree).segment (SearchStart (height p) s) out).weaken
    (price_bound lo hi) (by decide)

theorem both_search (ring : Ring retryExtra old dec p n k s) (primed : Primed p a sa t)
    (eq : SameInputs s t) (base : OfferBase s t) (h : Hash) :
    let d := height p
    let b := RingRows.price d.value.toNat 44
    ∃ u v, Charge h s u b 32881286 ∧ Charge h t v b 32881286 ∧
      SearchStart d s u ∧ SearchStart d t v ∧ SameRows u v ∧ OfferBase u v ∧ Prepared p a sa v := by
  intro d b
  obtain ⟨x,y,left,right,l,r,_,_⟩ := both_menus ring primed eq base h
  obtain ⟨u,lu,fu⟩ := to_search h ring.parameters l
  obtain ⟨v,rv,fv⟩ := to_search h primed.parameters r
  refine ⟨u,v,left.trans lu,right.trans rv,fu,fv,?_,base.seek fu.ready fv.ready,
    primed.seek fv.ready fv.storage⟩
  intro i hi j hj
  rw [fv.ready.records i hi,fu.ready.records i hi,eq.byte_eq i hi j hj]

#print axioms physical_search
#print axioms both_search
end Alias29.U2752.SignerLog.Scan.TargetStages
