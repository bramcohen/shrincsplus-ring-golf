import SplitDecoder
namespace Alias29.U2752.SplitDecoder
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen hiding rank
open Uniform2753.CountScreen.Rates (hits)
open RankFront (rank rank_eq)
set_option autoImplicit false
def observe (l : Fin 4) (t : MachineState) : Option (Draw.Entry l.val) :=
 let q := t.getReg .x29
 if q < BitVec.ofNat 64 (hits * newCT l.val) then
  let carry := ((q % BitVec.ofNat 64 (newCT l.val)).setWidth 16).toNat
  let d := digits t l
  some ⟨carry, Uniform2752.CountScreen.rank (layer l.val) d, d⟩
 else none
variable {im : Image} {s t : MachineState} {l : Fin 4} {x : BitVec 144}
theorem Done.observe_eq (out : Done s t l (rank l x))
  (q : (s.getReg .x29).toNat = x.toNat / newNX l.val) :
  observe l t = Draw.decode l.val x := by
 have eq : t.getReg .x29 = (Draw.divide l.val x).1 := by
  rw [out.regs .x29 (by decide)]
  exact BitVec.eq_of_toNat_eq (q.trans (Draw.divide_eq l.isLt x).1.symm)
 have back := (out.total (rank_eq l x).2).2.2
 simp only [observe, eq, back]
 rw [out.words]
 rfl
#print axioms Done.observe_eq
end Alias29.U2752.SplitDecoder
