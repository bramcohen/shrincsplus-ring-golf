import VerifierPlainMark
import VerifierPlainSave

/-! One iteration from the cut load to either the next cut load or
the pair writer. Both limb stores and every mask bit are accounted for. -/
namespace Alias29.U2752.Verifier.Plain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen hiding row
open PairWrite (Ends Node src)
set_option autoImplicit false
set_option maxRecDepth 9500
set_option maxHeartbeats 1200000

structure Returned (u w : MachineState) (y : Node) : Prop extends ChainDigit.Value w y where
  pc : w.pc = 9176
  treeWord : w.getReg .x14 = u.getReg .x27
  regs : RegsPreserved scratch u w
  mem : ∀ p : Word, p.toNat < 4096 ∨ 4192 ≤ p.toNat → w.getMem p = u.getMem p

variable {s t o u w z : MachineState} {l : Fin 4} {v : Draw.Entry l.val}
  {xs ys : Ends} {i : Nat} {h : Hash}

theorem chain (d : Input s t o l v xs) (a : Live o u l ys i)
    (hi : i < (layer l.val).plain) (h : Hash) :
    let n := digit l v i
    ∃ w, Returned u w (ends h s l v xs i) ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+(42+19*n)) u) =
        (evalWithAnswerFn h (Riscv.execute image fuel w)).charge (42+151*n) n := by
  obtain ⟨first,pc,args,regs,tree,mem⟩ := mark d a hi
  obtain ⟨w,out,run⟩ := ChainDigit.Inline.run chainAt pc args (endpoint d hi).2 h
  refine ⟨w,⟨out.toValue,out.pc,(out.regs .x14 (by decide)).trans tree,
    regs.trans out.regs (fun _ hf => hf) (by decide),
    fun p hp => (out.mem p hp).trans (mem p)⟩, fun fuel => ?_⟩
  rw [show fuel+(42+19*digit l v i) = fuel+(21+19*digit l v i)+21 by omega,
    first.execute,evalWithAnswerFn_map,run,charge_charge,← Nat.add_assoc 21,Nat.zero_add]

theorem extend (a : Live o u l ys i) (hi : i < (layer l.val).plain)
    (r : Returned u w (ys i)) (b : Saved w z l i (ys i)) : Live o z l ys (i+1) := by
  have limit := hi.trans_le (size l).2
  have hf := addr limit (show 0 ≤ 8 by decide)
  have hs := addr limit (show 8 ≤ 8 by decide)
  have keep (j off : Nat) (hj : j < i) (ho : off ≤ 8) :
      z.getMem (src j off) = u.getMem (src j off) := by
    have k := addr (hj.trans limit) ho
    have lo : src j off ≠ src i 0 := by intro e; rw [e] at k; omega
    have mid : src j off ≠ src i 8 := by intro e; rw [e] at k; omega
    exact (b.mem _ lo mid).trans (r.mem _ (by omega))
  have mask : z.getReg .x24 = insert (u.getReg .x24) i (ys i) := by
    rw [b.mask,r.regs .x24 (by decide)]
  obtain ⟨fit,top,rest⟩ := mask_insert (by omega) a.small (ys i)
  have preserved : RegsPreserved clobber u z := r.regs.trans b.regs (by decide) (by decide)
  refine ⟨b.pc,b.ix,(b.regs .x1 (by decide)).trans ((r.regs .x1 (by decide)).trans a.saved),
    (b.regs .x9 (by decide)).trans ((r.regs .x9 (by decide)).trans a.selector),
    fun _ => (b.regs .x14 (by decide)).trans (r.treeWord.trans (a.regs .x27 (by decide))),
    ?_,?_,?_,by rw [mask]; exact fit,
    a.regs.trans preserved (fun _ ha => ha) (fun _ hb => hb),?_⟩
  · intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
    · exact b.lo
    · exact (keep j 0 lt (by decide)).trans (a.lo j lt)
  · intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
    · exact b.mid
    · exact (keep j 8 lt (by decide)).trans (a.mid j lt)
  · intro j hj
    rw [mask]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
    · exact top
    · exact (rest j lt).trans (a.mask j lt)
  · intro p hp hz
    have lo : p ≠ src i 0 := by intro e; rw [e] at hz; omega
    have mid : p ≠ src i 8 := by intro e; rw [e] at hz; omega
    exact (b.mem _ lo mid).trans ((r.mem _ hp).trans (a.mem p hp (by omega)))

theorem turn (d : Input s t o l v xs) (a : Live o u l (ends h s l v xs) i)
    (hi : i < (layer l.val).plain) :
    let n := digit l v i
    ∃ z, Live o z l (ends h s l v xs) (i+1) ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+(51+19*n)) u) =
        (evalWithAnswerFn h (Riscv.execute image fuel z)).charge (51+151*n) n := by
  obtain ⟨w,r,run⟩ := chain d a hi h
  have ix := (r.regs .x25 (by decide)).trans a.ix
  have bound := (r.regs .x3 (by decide)).trans ((a.regs .x3 (by decide)).trans d.plain)
  obtain ⟨z,st,b⟩ := store hi r.pc ix bound r.toValue
  refine ⟨z,extend a hi r b,fun fuel => ?_⟩
  rw [show fuel+(51+19*digit l v i) = fuel+9+(42+19*digit l v i) by omega,
    run,st.execute,evalWithAnswerFn_map,charge_charge]
  congr 1
  omega

end Alias29.U2752.Verifier.Plain
