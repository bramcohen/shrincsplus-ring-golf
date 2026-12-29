import HT3KeygenSimRound

/-! Follow the ideal list of marks of one chain. The terminal write
preserves prior endpoints and supplies the last element for later
absorbing rounds. -/

namespace Alias29.U2752.Keygen.LeafSim
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree LeafMark Signer.HT3Marks
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

open HT3Triple (Active price)

variable {s t u : MachineState} {f d k n : Nat} {es : List Node} {x : Node}

private theorem finish (a : Active s f d (LeafMark.last d) es x)
    (hf : f < 412) (hd : d < 22) :
    ∃ t, Steps Mode.keygen.image s 10 13 t ∧ Complete .keygen s t f d ∧ End t d x := by
  obtain ⟨u,su,pc,_,ru,mu⟩ := mark a.ready.pc hf hd le_rfl
    a.ready.step a.ready.stop a.ready.ptr
  rw [if_pos rfl] at pc
  obtain ⟨t,ut,pt,digit,rt,lo,mid,high,mt⟩ := endpoint pc
    ((ru _ (by decide)).trans a.ready.digit) hd ((ru _ (by decide)).trans a.ready.ends)
  exact ⟨t,su.trans ut,⟨pt,digit,by simp [Pointers],ru.trans rt (by decide) (by decide),
    lo.trans (rt _ (by decide)).symm,mid.trans (rt _ (by decide)).symm,
    high.trans (rt _ (by decide)).symm,
    fun p _ n0 n8 n16 => (mt p n0 n8 n16).trans (mu p)⟩,
    lo.trans ((ru _ (by decide)).trans a.node.1),
    mid.trans ((ru _ (by decide)).trans a.node.2.1),
    high.trans ((ru _ (by decide)).trans a.node.2.2)⟩

private theorem prepend {xs : List Node} (ne : xs ≠ []) (last : End t d (xs.getLastD 0)) :
    End t d ((x :: xs).getLastD 0) := by
  cases xs with
  | nil => exact (ne rfl).elim
  | cons => exact last

private theorem suffix (a : Active s f d k es x) (hf : f < 412) (hd : d < 22)
    (stop : k+n = LeafMark.last d) :
    SimRun Mode.keygen.image s (Top.chain f d es k n x) (Fold.total (price d) k n + 10)
      (fun t xs c => Complete .keygen s t f d ∧ xs ≠ [] ∧ End t d (xs.getLastD 0) ∧
        c = ⟨Fold.total (price d) k n + 10,
          Fold.total (ordinary d) k n + 13 + n * ORACLE_QUERY_RISCV_CYCLES,n,n⟩) := by
  induction n generalizing s k x with
  | zero =>
    rw [Nat.add_zero] at stop
    subst k
    obtain ⟨t,st,done,last⟩ := finish a hf hd
    rw [Top.chain]
    refine (SimRun.of_steps_val [x] st).conseq le_rfl ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨done,by simp,last,by simp [Fold.total]⟩
  | succ n ih =>
    rw [Top.chain,Fold.total.eq_2,Nat.add_assoc _ _ 10]
    refine SimRun.bind_flat (round a hf hd (by omega)) ?_
    rintro u y _ ⟨next,regs,mem,rfl⟩ _
    have tail := (ih next (by omega)).map (fun xs => x :: xs)
    rw [map_eq_bind_pure_comp] at tail
    refine tail.conseq le_rfl ?_
    rintro t _ _ ⟨xs,⟨done,ne,last,rfl⟩,rfl⟩ _
    refine ⟨⟨done.pc,done.digit,done.ptr,fun r hr => (done.regs r hr).trans (regs r hr),
      done.lo,done.mid,done.hi,fun p hp a b c => (done.frame p hp a b c).trans (mem p hp)⟩,
      by simp,prepend ne last,?_⟩
    simp only [ExecCost.add,ExecCost.mk.injEq,Fold.total.eq_2,Nat.succ_mul]
    exact ⟨trivial,by omega,by omega,by omega⟩

private theorem prices : ∀ i : Fin 22,
    Fold.total (price i.val) 0 (LeafMark.last i.val) + 10 = (chainPrice .keygen i).1 ∧
    Fold.total (ordinary i.val) 0 (LeafMark.last i.val) + 13 = (chainPrice .keygen i).2 := by
  decide +kernel

/-- Execute the plain or absorbing chain, starting at the first mark.
Every answer sequence has the same instruction and cycle totals. -/
theorem chain (a : Active s f d 0 es x) (hf : f < 412) (hd : d < 22) :
    SimRun Mode.keygen.image s (Top.chain f d es 0 (Top.width d - 1) x)
      (LeafAll.instr .keygen d)
      (fun t xs c => Complete .keygen s t f d ∧ End t d (xs.getLastD 0) ∧
        c = ⟨LeafAll.instr .keygen d,
          LeafAll.ordinary .keygen d + LeafAll.calls d * ORACLE_QUERY_RISCV_CYCLES,
          LeafAll.calls d,LeafAll.calls d⟩) := by
  have run := suffix a hf hd (Nat.zero_add _)
  obtain ⟨steps,cycles⟩ := prices ⟨d,hd⟩
  dsimp only at steps cycles
  rw [steps,cycles] at run
  rw [← Signer.HT3Disclose.last_eq,LeafAll.instr,LeafAll.ordinary,dif_pos hd,dif_pos hd]
  exact run.conseq le_rfl fun _ _ _ h _ => ⟨h.1,h.2.2⟩

#print axioms chain
end Alias29.U2752.Keygen.LeafSim
