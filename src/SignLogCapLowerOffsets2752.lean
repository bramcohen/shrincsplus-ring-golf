import SignLogCapLowerFrames2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count cut addr)
open Uniform2752.JoinLabel (divisor)
set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000

open LowerFrames (leaf_index)
open LowerFrames (base addr_nat count_le)
variable {l : Layer} {s t : MachineState} {i j n m : Nat} {x y : Word}

theorem offset_num (hi : i < count l) (small : x.toNat < 64) :
    (addr i + x).toNat = base i + x.toNat := by
  have h := hi.trans_le (count_le l)
  rw [BitVec.toNat_add,addr_nat h.le,Nat.mod_eq_of_lt (by unfold base; omega)]

theorem offset_eq (hi : i < count l) (hj : j < count l)
    (hx : x.toNat < 64) (hy : y.toNat < 64) (eq : addr i + x = addr j + y) :
    i = j ∧ x = y := by
  have h := congrArg BitVec.toNat eq
  rw [offset_num hi hx,offset_num hj hy,base,base] at h
  exact ⟨by omega,BitVec.eq_of_toNat_eq (by omega)⟩

def Later (s t : MachineState) (j : Nat) := ∀ x : Word, x = 8 ∨ x = 16 ∨ x = 40 →
  t.getMem (addr j+x) = s.getMem (addr j+x)

theorem FrameRead.update (f : FrameRead l j n s) (same : Later s t j)
    (first : TopSeek.word t (addr j) 0 = lists l j) (last : TopSeek.word t (addr j) 4 = record l j m) :
    FrameRead l j m t := by
  refine ⟨first,last,?_,?_,?_,?_,?_⟩
  · rw [← f.limit,TopSeek.word,TopSeek.word,same _ (by left; rfl)]
  · rw [← f.md,TopSeek.word,TopSeek.word,same _ (by left; rfl)]
  · rw [← f.left,TopSeek.word,TopSeek.word,same _ (by right; left; rfl)]
  · rw [← f.par,TopSeek.word,TopSeek.word,same _ (by right; left; rfl)]
  · intro tip
    have tr := f.triple tip
    rw [TopSeek.word,same _ (by right; right; rfl)]
    exact tr

theorem FrameRead.move (f : FrameRead l j n s) (same : Later s t j)
    (first : t.getMem (addr j) = s.getMem (addr j)) : FrameRead l j n t := by
  apply f.update same
  · rw [← f.base,TopSeek.word,TopSeek.word,show alignToDword (BitVec.ofNat 64 0) = 0#64 from rfl,
      BitVec.add_zero,first]
  · rw [← f.finish,TopSeek.word,TopSeek.word,show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl,
      BitVec.add_zero,first]

#print axioms offset_eq
#print axioms FrameRead.update
#print axioms FrameRead.move
end Alias29.U2752.LogHeap.Meter
