import VerifierAbsorbSetup
import VerifierAbsorbAdvance

/-! One trip of the absorbing loop, including the final save and
branch. The count of HASH calls is exactly the decoded digit. -/
namespace Alias29.U2752.Verifier.Absorb
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen hiding row
open Uniform2753.CountScreen (Row)
open PairWrite (Ends Bank Prefix src dst)
open FoldRound (Node Address)
open PairSelector hiding row
open Pairs (selectorBase Selectors)
set_option autoImplicit false
set_option maxRecDepth 9500
set_option maxHeartbeats 950000

def result (h : Hash) (s : MachineState) (l : Fin 4) (v : Draw.Entry l.val)
    (i : Fin 9) (ys : Ends) :=
  ideal h l i ys (address s l i) (start l v i) (digit l v i) (markNode s l i)

def appendEnd (h : Hash) (s : MachineState) (l : Fin 4) (v : Draw.Entry l.val)
    (i : Fin 9) (ys : Ends) :=
  put ys (index l i.val) (result h s l v i ys)

variable {s u t w : MachineState} {l : Fin 4} {v : Draw.Entry l.val} {g : Tier}
  {i : Fin 9} {ys : Ends} {y : Node}

theorem returned (a : Prepared s u t l v i g ys) (out : Exit t w (g.pc+172) y) :
    Returned s u w l i g y := by
  refine ⟨?_,out.live,(out.regs .x14 (by decide)).trans a.tree,
    (out.regs .x9 (by decide)).trans a.ptr,a.regs.trans out.regs
      (fun _ h => h) (by decide),a.mem.trans out.mem⟩
  rw [out.next,BitVec.add_assoc]
  rfl

attribute [local irreducible] ideal image Riscv.execute

private theorem evaluate {z : MachineState} {h : Hash} {n : Nat}
    (first : Steps image u 42 42 t) (run : Cost image h t w n) (last : Steps image w 12 12 z) :
    ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+(55+21*n)) u) =
      (evalWithAnswerFn h (Riscv.execute image fuel z)).charge (55+153*n) n := by
  intro fuel
  unfold Cost at run
  rw [show fuel+(55+21*n) = fuel+12+(1+21*n)+42 by omega,first.execute,
    evalWithAnswerFn_map,run,last.execute,evalWithAnswerFn_map,charge_charge,charge_charge,
    Nat.add_zero,Nat.zero_add]
  congr 1
  omega

theorem turn (a : Live s u l v g i.val ys) (lo : g.head.val ≤ i.val) (hi : i.val < g.stop)
    (h : Hash) :
    let n := digit l v i
    ∃ z, Frame u z l i.val (i.val+1) ∧ Live s z l v g (i.val+1) (appendEnd h s l v i ys) ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+(55+21*n)) u) =
        (evalWithAnswerFn h (Riscv.execute image fuel z)).charge (55+153*n) n := by
  obtain ⟨t,first,b⟩ := prepare a lo hi
  obtain ⟨_,bound,_,small⟩ := endpoint a.toControl i
  obtain ⟨w,out,run⟩ := loop (loopAt g) b.gate bound small h
  have r := returned b out
  obtain ⟨z,last,saved⟩ := store r.pc ((r.regs .x25 (by decide)).trans a.pos)
    ((r.regs .x3 (by decide)).trans a.limit) r.live
  obtain ⟨fr,ready⟩ := advance a lo r saved
  exact ⟨z,fr,ready,evaluate first run last⟩

end Alias29.U2752.Verifier.Absorb
