import SignLogCapChildRingBegin2752
import SignLogRingSetup2752

/-! See docs/reduction/SignLogCapChildRingBounds2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.RecordBound
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 15000

variable {s t u v : MachineState} {i j k d n b : Nat}

open LogCharge (siblingTag guardTag)

theorem serial (j : ℕ) (x : BitVec 16) (y : BitVec 8) :
    (x.zeroExtend 64 <<< (14:Nat)) + factor j + (y.zeroExtend 64 <<< (8:Nat)) =
      w (Base x.toNat j + 256*y.toNat) := by
  have hx : x.zeroExtend 64 = w x.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,w,BitVec.toNat_ofNat]
  have hy : y.zeroExtend 64 = w y.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,w,BitVec.toNat_ofNat]
  rw [hx,hy,factor,w_shl,w_shl,w_add,w_add,Base,show y.toNat*2^8 = 256*y.toNat by omega]

theorem guard_serial (j : ℕ) (x : BitVec 16) (y : BitVec 8) :
    (x.zeroExtend 64 <<< (14:Nat)) + factor j + ((y.zeroExtend 64 + 13#64) <<< (8:Nat)) =
      w (Base x.toNat j + 256*(y.toNat+13)) := by
  have hx : x.zeroExtend 64 = w x.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,w,BitVec.toNat_ofNat]
  have hy : y.zeroExtend 64 = w y.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,w,BitVec.toNat_ofNat]
  rw [hx,hy,show 13#64 = w 13 from rfl,factor,w_shl,w_add,w_add,w_shl,w_add,Base,
    show (y.toNat+13)*2^8 = 256*(y.toNat+13) by omega]

structure InRange (d : ℕ) (s : MachineState) : Prop where
  sibling : ∀ j, 2 ≤ j → j ≤ 45 → (extractHalfword (s.getMem (addr j)) 1).toNat < width d j
  digit : ∀ j, 2 ≤ j → j ≤ 45 → (extractByte (s.getMem (addr j)) 6).toNat ≤ degree s j
  owner : (extractHalfword (s.getMem (addr 45)) 0).toNat < width d 45
  guard : (s.getByte 5166).toNat ≤ 22
  last : (extractByte (s.getMem (addr 45)) 6).toNat ≤ 13

theorem InRange.move (ok : InRange d s) (f : Frame s t) : InRange d t := by
  have metaWord (j : Nat) (hj : j ≤ 45) : t.getMem (addr j) = s.getMem (addr j) := by
    apply f
    right; right; right; left
    simp only [addr,w,BitVec.toNat_ofNat]
    omega
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro j lo hi
    rw [metaWord j hi]
    exact ok.sibling j lo hi
  · intro j lo hi
    rw [metaWord j hi,f.degree_eq hi]
    exact ok.digit j lo hi
  · rw [metaWord 45 le_rfl]
    exact ok.owner
  · change (extractByte (t.getMem 5160) 6).toNat ≤ 22
    rw [f 5160 (by decide)]
    exact ok.guard
  · rw [metaWord 45 le_rfl]
    exact ok.last

theorem InRange.start (ok : InRange d s) (tags : LogCharge.Tags j s t)
    (rad : j ≠ 45 → s.getReg .x3 = 131) : StartOK t j := by
  constructor
  · intro zero
    exact tags.radix.trans (rad fun eq => tags.seed eq zero)
  · intro nonzero i hi
    have eq : j = 45 := by
      by_contra no
      exact nonzero (tags.guard.trans (if_neg no))
    subst j
    rw [tags.want,siblingTag,serial]
    exact wideMiss i _ hi (lt_of_lt_of_le (ok.sibling 45 (by decide) le_rfl) (width_max d 45)) ok.last

end Alias29.U2752.Signer.Scan.RingRows.RecordBound
