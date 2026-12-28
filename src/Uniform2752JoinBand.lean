import Uniform2752JoinTipOutput

/-! Convert the word-preservation contracts of the batch loop into
preservation of whole child values and of the label and TWIN pair.
All offsets are byte offsets. -/

namespace Alias29.U2752.JoinBand
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinPackets (Body)
open Uniform2752.JoinClean (Value)
open TopBatch (read Valid small)
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (read_word)
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 12000

def Band (s t : MachineState) (a b : Nat) :=
  ∀ z, a ≤ z → z+4 ≤ b → Valid z → read t z = read s z

structure Entry (s : MachineState) (p : Word) (m : Nat) (v : Value) : Prop where
  value : JoinWrite.At s p v
  label : (extractWord32 (s.getMem (p+24)) 0).toNat = v.val % 2^120 % m
  flag : extractWord32 (s.getMem (p+24)) 1 = 0

def Stored (s : MachineState) (a m : Nat) (value : Body → Value) (A : List Body) :=
  ∀ i (hi : i < A.length), Entry s (TopBatch.w (a+32*i)) m (value A[i])

def Data (s : MachineState) (a : Nat) (value : Body → Value) (A : List Body) :=
  ∀ i (hi : i < A.length), JoinWrite.At s (TopBatch.w (a+32*i)) (value A[i])

variable {s t : MachineState} {a b m : Nat} {value : Body → Value} {A : List Body}

private theorem halves (x y : Word) (lo : extractWord32 x 0 = extractWord32 y 0)
    (hi : extractWord32 x 1 = extractWord32 y 1) : x = y := by
  have l := congrArg BitVec.toNat lo
  have h := congrArg BitVec.toNat hi
  simp [extractWord32,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow] at l h
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have := y.isLt
  omega

theorem low (s : MachineState) (p : Word) (al : p.toNat % 8 = 0) :
    read s p.toNat = (extractWord32 (s.getMem p) 0).toNat := by
  have e := read_word s p al 0
  change read s p.toNat = ((extractWord32 (s.getMem (p+0#64)) 0).zeroExtend 64).toNat at e
  rw [BitVec.add_zero,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide)] at e
  exact e

theorem high (s : MachineState) (p : Word) (al : p.toNat % 8 = 0) :
    read s (p.toNat+4) = (extractWord32 (s.getMem p) 1).toNat := by
  have e := read_word s p al 4
  change read s (p.toNat+4) = ((extractWord32 (s.getMem (p+0#64)) 1).zeroExtend 64).toNat at e
  rw [BitVec.add_zero,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide)] at e
  exact e

theorem Band.word (h : Band s t a b) (lim : b ≤ 2^24) (p : Word)
    (al : p.toNat % 8 = 0) (lo : a ≤ p.toNat) (hi : p.toNat+8 ≤ b) :
    t.getMem p = s.getMem p := by
  apply halves
  · apply BitVec.eq_of_toNat_eq
    rw [← low t p al,← low s p al]
    exact h _ lo (by omega) ⟨by omega,by omega⟩
  · apply BitVec.eq_of_toNat_eq
    rw [← high t p al,← high s p al]
    exact h _ (by omega) hi ⟨by omega,by omega⟩

theorem Band.part (h : Band s t a b) (lim : b ≤ 2^24) (al : a%8 = 0)
    {i : Nat} (room : a+32*(i+1) ≤ b) (off : Word) (align : off.toNat%8 = 0)
    (fits : off.toNat ≤ 24) :
    t.getMem (TopBatch.w (a+32*i)+off) = s.getMem (TopBatch.w (a+32*i)+off) := by
  have pos : (TopBatch.w (a+32*i)).toNat = a+32*i := small (by omega)
  have eq : (TopBatch.w (a+32*i)+off).toNat = a+32*i+off.toNat := by
    rw [BitVec.toNat_add_of_lt (by omega),pos]
  exact h.word lim _ (by omega) (by omega) (by omega)

theorem Band.data (h : Band s t a b) (lim : b ≤ 2^24) (al : a%8 = 0)
    (room : a+32*A.length ≤ b) (d : Data s a value A) : Data t a value A := by
  intro i hi
  have cell := h.part lim al (i := i) (by omega)
  have first := cell 0#64 (by decide) (by decide)
  rw [BitVec.add_zero] at first
  rw [JoinWrite.At,first,cell 8 (by decide) (by decide)]
  exact d i hi

theorem Stored.data (d : Stored s a m value A) : Data s a value A :=
  fun i hi => (d i hi).value

theorem Band.stored (h : Band s t a b) (lim : b ≤ 2^24) (al : a%8 = 0)
    (room : a+32*A.length ≤ b) (d : Stored s a m value A) : Stored t a m value A := by
  intro i hi
  have field := h.part lim al (i := i) (by omega) 24 (by decide) (by decide)
  exact ⟨h.data lim al room d.data i hi,by rw [field];exact (d i hi).label,
    by rw [field];exact (d i hi).flag⟩

theorem Stored.fields (d : Stored s a m value A)
    (al : a%8 = 0) (room : a+32*A.length ≤ 2^24) (i : Nat) (hi : i < A.length) :
    read s (a+32*i+24) = (value A[i]).val % 2^120 % m ∧ read s (a+32*i+28) = 0 := by
  let p := TopBatch.w (a+32*i)+24
  have pos : p.toNat = a+32*i+24 := by
    have e : (TopBatch.w (a+32*i)).toNat = a+32*i := small (by omega)
    unfold p
    rw [BitVec.toNat_add_of_lt (by change (TopBatch.w (a+32*i)).toNat+24 < 2^64;omega),e]
    rfl
  have align : p.toNat%8 = 0 := by omega
  rw [show a+32*i+28 = p.toNat+4 by omega,← pos,low s p align,high s p align]
  exact ⟨(d i hi).label,by unfold p;rw [(d i hi).flag];rfl⟩

#print axioms Band.stored
#print axioms Stored.fields
end Alias29.U2752.JoinBand
