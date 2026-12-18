import Alias29RetryProgram
namespace Alias29.Images.Loop
open Digest Hot Retry ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
noncomputable section
set_option maxHeartbeats 100000
set_option maxRecDepth 3500

variable {step : Body} {q : Word → Query} {P : Guard} {s : Hot.Filter} {n k : Nat}
    {i : Word} {x : Accepted} {m : Miss} {u : MachineState} {c d : ExecCost}

def Runs (step : Body) (q : Word → Query) (P : Guard) (k : Nat) :=
  ∀ (s : Hot.Filter) (n : Nat) (i : Word) (u : MachineState),
    ReadyAt q s n k i u → P u →
    SimRun Sign.image u (program step q k s n i) (fuel n k) (Post n k)

theorem addCost (hc : c.calls ≤ n) (a : ScanBudget c) (b : StepBudget d)
    {l : Nat} (hl : l ≤ 26) {e : ExecCost} (h : Budget (n-c.calls) k e) :
    Budget n (k+1) (c.add (d.add ((ExecCost.mk l l 0 0).add e))) := by
  unfold ScanBudget at a
  unfold StepBudget at b
  unfold Budget at *
  simp only [ExecCost.add]
  omega

theorem endCost (hc : c.calls ≤ n) (a : ScanBudget c) (b : StepBudget d) :
    Budget n (k+1) (c.add d) := by
  unfold ScanBudget at a
  unfold StepBudget at b
  unfold Budget
  simp only [ExecCost.add]
  omega

theorem missRun (ih : Runs step q P k) (hc : c.calls ≤ n) (a : ScanBudget c)
    (b : StepBudget d) (hd : d.steps ≤ stepFuel)
    (r : Missed q s (n-c.calls+1) (k+1) i x m u) (pr : Recover P u) :
    SimRun Sign.image u (program step q k (update s x m) (n-c.calls) (i+1))
      (fuel n (k+1)-c.steps-d.steps)
      (fun t o e => Post n (k+1) t o (c.add (d.add e))) := by
  obtain ⟨j,z,g,hj,branches⟩ := retryGuard r pr
  have avail : j+fuel (n-c.calls) k ≤ fuel n (k+1)-c.steps-d.steps := by
    unfold fuel
    unfold stepFuel at hd
    unfold ScanBudget at a
    omega
  rcases branches with ⟨h,hz⟩|⟨e,halt⟩
  · apply (SimRun.steps_then g (ih _ _ _ _ h hz)).conseq avail
    rintro t o _ ⟨e,⟨done,pay⟩,_,rfl⟩ _
    exact ⟨done,addCost hc a b hj pay⟩
  · have stop : program step q k (update s x m) (n-c.calls) (i+1) = pure none := by
      rcases e with en|ek
      · rw [en];cases k <;> rw [program]
      · rw [ek,program]
    rw [stop]
    refine (SimRun.of_steps_val none g).conseq (by omega) ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    have hz : Budget (n-c.calls) k ExecCost.zero := by unfold Budget ExecCost.zero;simp
    exact ⟨halt,by simpa using addCost hc a b hj hz⟩
#print axioms missRun
end
end Alias29.Images.Loop
