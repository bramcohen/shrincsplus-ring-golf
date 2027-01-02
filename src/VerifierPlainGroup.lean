import VerifierPlainTurn

/-! Run all 12 or 13 ordinary digits. Every call costs one block,
and a zero digit still loads and saves its original signature mark. -/
namespace Alias29.U2752.Verifier.Plain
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

end Alias29.U2752.Verifier.Plain
