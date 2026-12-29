import SignLogRingClear2752
import SignLogRingSeek2752

/-! The two charged ring prefixes arrive at menu clear with the
same live metadata. See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place)
open Stores.RingMeta (SameInputs SameRows)
open Attached.Route (Ring height)
open RingRows.LogCharge (AtClear to_clear ring_segment)
open RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000
attribute [local irreducible] RingRows.price

variable {s t u v old d : MachineState} {n k depth : ℕ} {sa : Salt} {p : Place} {a : BitVec 256}

theorem OfferBase.clear (f : OfferBase s t) (l : AtClear depth s u) (r : AtClear depth t v) :
    OfferBase u v :=
  ⟨(r.fields 4328 (by decide) (by decide)).trans
     (f.tag.trans (l.fields 4328 (by decide) (by decide)).symm),
   (r.fields 4320 (by decide) (by decide)).trans
     (f.pos.trans (l.fields 4320 (by decide) (by decide)).symm),
   (r.saved 0x18f0 (by decide) (by decide)).trans
     (f.target.trans (l.saved 0x18f0 (by decide) (by decide)).symm)⟩

theorem clear_rows (eq : SameInputs s t) (l : AtClear depth s u) (r : AtClear depth t v) :
    SameRows u v := by
  intro i hi j hj
  rw [r.records i hi,l.records i hi,eq.byte_eq i hi j hj]

theorem physical_ring (ring : Ring retryExtra old d p n k s) (h : Hash) :
    FixedSegment image h (AtClear (height p).value.toNat s) s 807293 45051910 :=
  ring_segment h ring.pc ring.base (congrArg BitVec.toNat ring.height)
    (by cases height p <;> decide) (by cases height p <;> decide) ring.parameters.caps

theorem both_rings (ring : Ring retryExtra old d p n k s) (primed : Primed p a sa t)
    (eq : SameInputs s t) (base : OfferBase s t) (h : Hash) :
    let depth := (height p).value.toNat
    let b := RingRows.price depth 44
    ∃ u v, Charge h s u b 32853187 ∧ Charge h t v b 32853187 ∧
      AtClear depth s u ∧ AtClear depth t v ∧ SameRows u v ∧ OfferBase u v := by
  intro depth b
  have lo : 4 ≤ depth := by unfold depth; cases height p <;> decide
  have hi : depth ≤ 6 := by unfold depth; cases height p <;> decide
  obtain ⟨u,left,l⟩ := to_clear h ring.pc ring.base (congrArg BitVec.toNat ring.height)
    lo hi ring.parameters.caps
  obtain ⟨v,right,r⟩ := to_clear h primed.pc primed.stack (congrArg BitVec.toNat primed.height)
    lo hi primed.parameters.caps
  exact ⟨u,v,left,right,l,r,clear_rows eq l r,base.clear l r⟩

#print axioms OfferBase.clear
#print axioms clear_rows
#print axioms physical_ring
#print axioms both_rings
end Alias29.U2752.SignerLog.Scan.TargetStages
