import RankFront
import DrawResidualWords

/-! §3.4. The two remainder words produced by the draw suffice. The
high half has only 48 significant bits. No separate 112-bit mask,
rank-validity test or reload of the draw quotient is required. This
block does not implement the separate rejected-tail decision. -/

namespace Alias29.U2752.RankFront
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen (newNX)
open Uniform2752.CountScreen.Draw (divide_eq)
set_option autoImplicit false

def rank (l : Fin 4) (x : BitVec 144) :=
  (Uniform2752.CountScreen.Draw.divide l.val x).2.setWidth 112

theorem rank_eq (l : Fin 4) (x : BitVec 144) :
    (rank l x).toNat = x.toNat % newNX l.val ∧ (rank l x).toNat < newNX l.val := by
  obtain ⟨pos,_,_,size,_⟩ := Uniform2752.CountScreen.Draw.widths l.val l.isLt
  have small := Nat.mod_lt x.toNat pos
  rw [rank, BitVec.toNat_setWidth, (divide_eq l.isLt x).2,
    Nat.mod_eq_of_lt (small.trans size)]
  exact ⟨rfl,small⟩

variable {im : Image} {s : MachineState} {l : Fin 4}

/-- Interface to the two words of `DrawResidual.Registers.input` at
x5 and x6. The x29 quotient survives for the following carry check. -/
theorem fromDraw (hc : CodeAt im s.pc code) (h : Loaded s)
    (index : s.getReg .x23 = BitVec.ofNat 64 l.val) (x : BitVec 144)
    (remainder : DrawResidual.words (s.getReg .x6) (s.getReg .x5) =
      x.toNat % newNX l.val) :
    let z := (rank l x).setWidth 128
    ∃ t, Steps im s (instructions l z) (cycles l z) t ∧ Done s t l z ∧
      Selected t l z ∧ t.getReg .x29 = s.getReg .x29 := by
  intro z
  obtain ⟨eq, valid⟩ := rank_eq l x
  have value : z.toNat = (rank l x).toNat := BitVec.toNat_setWidth_of_le (by decide)
  have pair : (s.getReg .x6).toNat * 2^64 + (s.getReg .x5).toNat = z.toNat :=
    remainder.trans (eq.symm.trans value.symm)
  have lo := (s.getReg .x5).isLt
  have lower : s.getReg .x5 = RankProduct.lo z := by
    apply BitVec.eq_of_toNat_eq
    rw [(RankProduct.limbs _).1]
    omega
  have upper : s.getReg .x6 = RankProduct.hi z := by
    apply BitVec.eq_of_toNat_eq
    rw [(RankProduct.limbs _).2]
    omega
  obtain ⟨t,step,out⟩ := run hc h index lower upper
  exact ⟨t,step,out,out.valid (value.trans_lt valid),out.regs .x29 (by decide)⟩

#print axioms rank_eq
#print axioms fromDraw
end Alias29.U2752.RankFront
