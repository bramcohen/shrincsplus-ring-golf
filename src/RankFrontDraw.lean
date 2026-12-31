import RankFront
import DrawResidualWords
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
#print axioms rank_eq
end Alias29.U2752.RankFront
