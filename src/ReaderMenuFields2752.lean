import ReaderMenuWalk2752
import ReaderOwnerMark2752
import SignLogRetainedFields2752
import SignLogA5MatchFresh2752

/-! See ReaderMenuFields2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open PathWire (profile observed)
open Reveal.Opening (Row record)
open Signer.MenuChain (load)
open Signer.OwnerTip (w)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {x : Paid} {d t z s i : MachineState}

def selectedPtr (x : Paid) (s : MachineState) :=
  OwnerPath.chosen x.rowIndex 0 (observed (profile x.p) x.rowIndex s)

def halvesAt (x : Paid) (s : MachineState) :=
  Row.half.child s (selectedPtr x s)

theorem childrenAt {b : ℕ} (ptr : selectedPtr x s = w b)
    (al : b % 8 = 0) (hi : b+32 ≤ 0x800000) :
    (halvesAt x s false,halvesAt x s true) = Lower.children s (selectedPtr x s) := by
  obtain ⟨lo,up⟩ := Live.halves s al hi 16 (.inl rfl)
  have left : Row.half.addr (w b) false = w (b+16) := by
    unfold Row.addr w
    simp only [Bool.false_eq_true,if_false,BitVec.add_zero,BitVec.ofNat_add]
    <;> rfl
  have right : Row.half.addr (w b) true = w (b+(16+4)) := by
    rw [show b+(16+4) = b+4+16 by omega]
    unfold Row.addr w
    simp only [BitVec.ofNat_add]
    <;> rfl
  unfold halvesAt Row.child
  rw [ptr,left,right,lo,up]
  <;> rfl

theorem sideAt (s : MachineState) (r : Row) (A : Uniform2752.Digest.Accepted) (j : ℕ)
    (e : (s.getByte r.slot).toNat = Alias29.U2752.Verifier.Forward.direction (Alias29.U2752.Verifier.Forward.route A) j) :
    r.side s = pickSide A j := by
  unfold Row.side pickSide
  rw [← e]
  by_cases h : (s.getByte r.slot).toNat = 1
  · have one : s.getByte r.slot = 1 := BitVec.eq_of_toNat_eq h
    rw [one]
    decide
  · have ne : s.getByte r.slot ≠ 1 := fun a => h (by rw [a] <;> rfl)
    simp [ne,h]

theorem nonceLow (u v : Word) (b : BitVec 32) (n : Fin 5)
    (eq : n.val = (u ++ (v ++ b.zeroExtend 64)).toNat) : n.val = b.toNat := by
  rw [BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt (v ++ b.zeroExtend 64).isLt,
    BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt (b.zeroExtend 64).isLt,
    Nat.shiftLeft_eq,Nat.shiftLeft_eq,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide)] at eq
  omega

variable (r : Retained x d t z s i)

theorem halfMark :
    (Alias29.U2752.Verifier.RingWalk.fields r.a r.wire).mark 0 =
      nodeOf (load s (halvesAt x s (!Row.half.side s)+24)) := by
  change Alias29.U2752.Verifier.Unpack.node (r.wire.marks 0).val = _
  rw [r.markField]
  unfold Retained.fieldAt
  rw [r.idx]
  exact markLoad s _

theorem quarterMark :
    (Alias29.U2752.Verifier.RingWalk.fields r.a r.wire).mark 1 =
      nodeOf (load s (Row.quarter.child s (halvesAt x s (Row.half.side s))
        (!Row.quarter.side s)+24)) := by
  change Alias29.U2752.Verifier.Unpack.node (r.wire.marks 1).val = _
  rw [r.markField]
  unfold Retained.fieldAt
  rw [r.idx]
  exact markLoad s _

theorem quarterNonce :
    r.wire.ringNonce.val = (s.getWord32
      (Row.quarter.child s (halvesAt x s (Row.half.side s)) (Row.quarter.side s)+48)).toNat := by
  have field : r.wire.ringNonce.val = r.fieldAt 138 := rfl
  refine nonceLow (s.getMem 0x70d00) (s.getMem 0x70cf8) _ r.wire.ringNonce ?_
  rw [field]
  unfold Retained.fieldAt
  rw [r.idx]
  <;> rfl

#print axioms selectedPtr
#print axioms halvesAt
#print axioms childrenAt
#print axioms sideAt
#print axioms nonceLow
#print axioms halfMark
#print axioms quarterMark
#print axioms quarterNonce
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
end
