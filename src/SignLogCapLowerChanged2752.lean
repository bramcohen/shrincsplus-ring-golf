import SignLogCapLowerSources2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count count_le addr addr_nat base)
open TopSeek.Deep (Changed)
open TopSeek (stateAddr)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {l : Layer} {s t : MachineState} {i n m : Nat} {w : Word}

theorem frame_gap (hi : i < count l) : addr (i/2) + 8 ≠ addr i + 24 := by
  have small := hi.trans_le (count_le l)
  intro eq
  have h := congrArg BitVec.toNat eq
  rw [BitVec.toNat_add,BitVec.toNat_add,addr_nat (by omega),addr_nat small.le,base,base] at h
  change (0x92000 + 64 * (i / 2) + 8) % 2^64 =
    (0x92000 + 64 * i + 24) % 2^64 at h
  omega

theorem table_changed (hi : i < count l) (ptr : s.getReg .x4 = addr i)
    (parent : TopHash.parent s = addr (i/2)) (out : Changed s t w)
    (tab : HT3.Matched.Table s n m) :
    HT3.Matched.Table t n m ∧ TopHash.parent t = addr (i/2) := by
  have keep : t.getMem (s.getReg .x4) = s.getMem (s.getReg .x4) := by
    apply out.keep
    unfold stateAddr
    intro eq
    have bad := (BitVec.add_right_inj (s.getReg .x4)).mp
      ((BitVec.add_zero _).trans eq)
    exact absurd bad (by decide)
  have par : TopHash.parent t = TopHash.parent s := by
    rw [TopHash.parent,TopHash.parent,out.frame,out.keep]
    rw [stateAddr,Ne,BitVec.add_right_inj]
    decide
  have md : TopHash.modulus t = TopHash.modulus s := by
    rw [TopHash.modulus,TopHash.modulus,par,out.keep]
    rw [stateAddr,ptr,parent]
    exact frame_gap hi
  have start : TopHash.start t = TopHash.start s := by
    rw [TopHash.start,TopHash.start,out.frame,keep]
  have pos : TopHash.slot t = TopHash.slot s := by
    rw [TopHash.slot,TopHash.slot,out.frame,keep]
  have space : TopHash.Space t := by
    constructor <;> simp only [out.frame,par,pos]
    exacts [tab.space.nodeFrame,tab.space.parentFrame,tab.space.dest,
      tab.space.nodeBefore,tab.space.parentBefore]
  refine ⟨⟨space,?_,?_,?_,tab.fit,md.trans tab.modEq⟩,par.trans parent⟩
  · rw [out.frame,start]; exact tab.before
  · rw [start]; exact tab.aligned
  · rw [start,pos]; exact tab.count

#print axioms frame_gap
#print axioms table_changed
end Alias29.U2752.LogHeap.Meter
