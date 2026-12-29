import HT3KeygenSimOne

/-! Compose the 22 keygen chains with the list of endpoints returned
by this branch, using the existing per-digit instruction table. -/

namespace Alias29.U2752.Keygen.LeafSim
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree LeafMark Signer.HT3Marks
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

open LeafAll (AtChain loopRegs OutsideLoop chainSteps chainCycles calls)

variable {s : MachineState} {f d n X k : Nat} {es : List Node}

private def loopCost (n d k : Nat) : ExecCost :=
  ⟨chainSteps .keygen n d k,chainCycles .keygen n d k,
    Fold.total calls d k,Fold.total calls d k⟩

private theorem succ_cost (n d k : Nat) :
    (chainCost n d).add (loopCost n (d+1) k) = loopCost n d (k+1) := by
  rw [loopCost,loopCost,chainCost,ExecCost.add,ExecCost.mk.injEq]
  simp only [chainSteps,chainCycles,Fold.total.eq_2,Nat.mul_succ,
    Nat.add_mul _ _ ORACLE_QUERY_RISCV_CYCLES]
  exact ⟨by omega,by omega,trivial,trivial⟩

private theorem walk (a : Inputs s f n X) (pos : AtChain .keygen s f n d)
    (hn : 0 < n) (ends : Ends s d es) (stop : d+k = 22) :
    SimRun Mode.keygen.image s (Top.chains f (coefsOf n X) k d es) (loopCost n d k).steps
      (fun t ys c => AtChain .keygen t f n 22 ∧ Ends t 22 (es ++ Top.endpoints ys) ∧
        RegsPreserved loopRegs s t ∧ (∀ p, OutsideLoop .keygen p → t.getMem p = s.getMem p) ∧
        c = loopCost n d k) := by
  induction k generalizing s d es with
  | zero =>
    rw [Nat.add_zero] at stop
    subst d
    rw [Top.chains]
    refine (SimRun.of_steps_val [] (Steps.refl s)).conseq (Nat.zero_le _) ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    refine ⟨pos,?_,.refl _ _,fun _ _ => rfl,?_⟩
    · simpa [Top.endpoints] using ends
    · simp [loopCost,chainSteps,chainCycles,Fold.total]
  | succ k ih =>
    have hd : d < 22 := by omega
    rw [Top.chains,← succ_cost]
    refine SimRun.bind_flat (m₂ := (loopCost n (d+1) k).steps) (one a pos hn hd ends) ?_
    rintro u xs _ ⟨next,input,more,regs,mem,rfl⟩ _
    have tail := (ih input next more (by omega)).map (fun ys => xs :: ys)
    rw [map_eq_bind_pure_comp] at tail
    refine tail.conseq le_rfl ?_
    rintro t _ _ ⟨ys,⟨exit,all,rt,mt,rfl⟩,rfl⟩ _
    rw [List.append_assoc] at all
    exact ⟨exit,all,fun r hr => (rt r hr).trans (regs r hr),
      fun p hp => (mt p hp).trans (mem p hp),rfl⟩

/-- All chain queries of one leaf, ending immediately before the
three-node export. -/
theorem chains (a : Inputs s f n X) (pos : AtChain .keygen s f n 0) (hn : 0 < n) :
    SimRun Mode.keygen.image s (Top.leafMarks f (coefsOf n X))
      ((22 + 46*n)*22 + LeafAll.instructions .keygen)
      (fun t lf c => AtChain .keygen t f n 22 ∧ Ends t 22 (Top.endpoints lf) ∧
        RegsPreserved loopRegs s t ∧ (∀ p, OutsideLoop .keygen p → t.getMem p = s.getMem p) ∧
        c = ⟨(22 + 46*n)*22 + LeafAll.instructions .keygen,
          (25 + 67*n)*22 + LeafAll.residual .keygen + 923*ORACLE_QUERY_RISCV_CYCLES,923,923⟩) := by
  have run := walk (es := []) (k := 22) a pos hn ⟨rfl,by simp⟩ rfl
  obtain ⟨i,o,b⟩ := LeafAll.chain_prices .keygen
  rw [loopCost,chainSteps,chainCycles,i,o,b] at run
  exact run

#print axioms chains
end Alias29.U2752.Keygen.LeafSim
