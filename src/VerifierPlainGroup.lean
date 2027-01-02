import VerifierPlainMark
import VerifierPlainSave
namespace Alias29.U2752.Verifier.Plain
section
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
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen hiding row
open PairWrite (Ends)
open LayerDraw (row)
set_option autoImplicit false
set_option maxHeartbeats 800000

def calls (l : Fin 4) (v : Draw.Entry l.val) (k : Nat) :=
  ∑ i ∈ Finset.range k, digit l v i
def instructions (k n : Nat) := 4+51*k+19*n
def cycles (k n : Nat) := 4+51*k+151*n

variable {s t o u : MachineState} {l : Fin 4} {v : Draw.Entry l.val} {xs ys : Ends}

theorem runPrefix (d : Input s t o l v xs) (h : Hash) (k : Nat) (hk : k ≤ (layer l.val).plain) :
    let n := calls l v k
    ∃ u, Live o u l (ends h s l v xs) k ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + instructions k n) o) =
        (evalWithAnswerFn h (Riscv.execute image fuel u)).charge (cycles k n) n := by
  induction k with
  | zero =>
    obtain ⟨u,st,a⟩ := setup d (ends h s l v xs)
    refine ⟨u,a,fun fuel => ?_⟩
    simp only [calls, Finset.range_zero, Finset.sum_empty, instructions, cycles, Nat.mul_zero,
      Nat.add_zero, st.execute, evalWithAnswerFn_map]
  | succ k ih =>
    have hi : k < (layer l.val).plain := hk
    obtain ⟨u,a,go⟩ := ih hi.le
    obtain ⟨z,b,step⟩ := turn d a hi
    refine ⟨z,b,fun fuel => ?_⟩
    have next : calls l v (k+1) = calls l v k + digit l v k := Finset.sum_range_succ _ k
    rw [next, show fuel + instructions (k+1) (calls l v k + digit l v k) =
      fuel+(51+19*digit l v k)+instructions k (calls l v k) by unfold instructions; omega,
      go,step,charge_charge]
    unfold cycles
    congr 1
    omega

structure Done (s o u : MachineState) (l : Fin 4) (ys : Ends) : Prop where
  pc : u.pc = 9212
  bank : PairWrite.Bank u (LayerDraw.tree s l).toNat ys (layer l.val).plain
  index : u.getReg .x25 = BitVec.ofNat 64 (layer l.val).plain
  count : u.getReg .x3 = BitVec.ofNat 64 (layer l.val).plain
  saved : u.getReg .x1 = BitVec.ofNat 64 l.val
  cursor : u.getReg .x9 = row l + 192
  mask : (u.getReg .x24).toNat < 2^(layer l.val).plain
  data : LayerDraw.Rows u
  tables : RankFront.Loaded u
  regs : RegsPreserved clobber o u
  mem : ∀ p : Word, p.toNat < 4096 ∨ 4192 ≤ p.toNat →
    p.toNat < 5648 ∨ 5648+16*(layer l.val).plain ≤ p.toNat → u.getMem p = o.getMem p

theorem run (d : Input s t o l v xs) (h : Hash) :
    let k := (layer l.val).plain
    let n := calls l v k
    ∃ u, Done s o u l (ends h s l v xs) ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + instructions k n) o) =
        (evalWithAnswerFn h (Riscv.execute image fuel u)).charge (cycles k n) n := by
  obtain ⟨u,a,go⟩ := runPrefix d h _ le_rfl
  have pos : 0 < (layer l.val).plain := lt_of_lt_of_le (by decide) (size l).1
  refine ⟨u,⟨a.pc.trans (if_neg (lt_irrefl _)),⟨?_,a.lo,a.mid,a.mask⟩,a.ix,
    (a.regs .x3 (by decide)).trans d.plain, a.saved.trans d.index, ?_,a.small,
    a.rows le_rfl d.data,?_,a.regs,a.mem⟩,go⟩
  · rw [a.treeWord pos,d.tree,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  · rw [a.selector,d.ptr]
  · apply d.tables.keep
    intro p lo _
    have start : 8192 ≤ RankFront.start := by decide
    exact a.read le_rfl p (start.trans lo)
end
end Alias29.U2752.Verifier.Plain
