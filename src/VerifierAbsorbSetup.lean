import VerifierAbsorbMark
import VerifierAbsorbLoop

/-! Form the running header and read this digit's selector row.
The halfword cursor starts one past the first lookup, even for
a digit of length zero. -/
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

open LayerDraw (row)

structure Prepared (s u t : MachineState) (l : Fin 4) (v : Draw.Entry l.val)
    (i : Fin 9) (g : Tier) (ys : Ends) : Prop where
  gate : Gate t (g.pc+172) l i ys (address s l i) (start l v i) (digit l v i) (markNode s l i)
  tree : t.getReg .x14 = BitVec.ofNat 64 (LayerDraw.tree s l).toNat
  ptr : t.getReg .x9 = sel l (i.val+1)
  regs : RegsPreserved scratch u t
  mem : Keeps u t

variable {s u w : MachineState} {l : Fin 4} {v : Draw.Entry l.val} {g : Tier}
  {i : Fin 9} {ys : Ends}

private theorem admissible (i : Fin 9) (ptr : w.getReg .x9 = sel l i.val) :
    setupRun.res.obligs w := by
  simp only [Result.obligs,setupRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr]
  clear ptr
  revert l i
  decide +kernel

private theorem setupCount (r : Word) (n : Nat) :
    r + (BitVec.ofNat 64 n <<< (1 : Nat)) = r + BitVec.ofNat 64 (2*n) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow,Nat.mul_comm,BitVec.ofNat_mul]
  rfl

theorem prepare (a : Live s u l v g i.val ys) (lo : g.head.val ≤ i.val) (hi : i.val < g.stop) :
    ∃ t, Steps image u 42 42 t ∧ Prepared s u t l v i g ys := by
  obtain ⟨w,first,b⟩ := mark a hi
  have ptr := (b.regs .x9 (by decide)).trans a.selector
  have data : LayerDraw.Rows (u.setReg .x9 (row l + 192)) := fun j k => a.data j k
  have read : w.getMem (w.getReg .x9) = rowPtr l i := by
    rw [b.mem,ptr]
    exact (Pairs.selector data (l := l) rfl i).2
  have step := symRun_reloc setupRun rfl (setupAt g) w b.pc (admissible i ptr)
  rw [show setupRun.res.pc.eval w = 0x1000#64 + 84#64 by rfl,bv_reloc_pc0] at step
  let t := setupRun.res.st.toState w (g.pc+84+84)
  have mem : Keeps u t := by
    intro q hq
    rw [← b.mem q]
    apply ChainDigit.keep w q hq.1 setupRun.res.st.mem
    simp [setupRun.res,Addr.eval]
  have regs : RegsPreserved scratch w t :=
    SymState.regsPreserved (st := setupRun.res.st) (by decide) w _
  have pairs := a.pairs
  unfold Prefix at pairs
  rw [g.slots l i lo hi] at pairs
  have bound := (endpoint a.toControl i).2.2.2
  refine ⟨t,first.trans step,⟨⟨.inl ?_,⟨read,mem.selectors a.selectors⟩,
    ⟨b.node,rfl,rfl,rfl,?_,?_,rfl,rfl⟩,mem.prefix pairs⟩,b.tree,?_,
    b.regs.trans regs (by decide) (fun _ h => h),mem⟩⟩
  · change g.pc + 84#64 + 84#64 = g.pc + 172 - 4#64
    rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  · change w.getReg .x13 + (w.getReg .x15 <<< (33 : Nat)) = _
    rw [b.low,b.start]
    exact ChainDigit.header_init (Plain.address s l (index l i.val)) (st := start l v i) (by omega)
  · change w.getMem (w.getReg .x9) + (w.getReg .x16 <<< (1 : Nat)) = _
    rw [read,b.count,setupCount]
    rfl
  · change w.getReg .x9 + 8#64 = _
    rw [ptr,sel,sel,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]

end Alias29.U2752.Verifier.Absorb
