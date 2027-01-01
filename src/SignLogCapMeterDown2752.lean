import SignLogCapMeterSum2752

/-! See docs/reduction/LogCapMeter2752.md. -/
namespace Alias29.U2752.Top.Mem.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {im : Image} {T : Leaves} {R : ℕ → MachineState → Heap → Prop}

def Charge (b extra : ℕ) (c : ExecCost) : Prop :=
  c.blocks ≤ b ∧ c.cycles ≤ c.steps + 147*c.blocks + extra

theorem Charge.add {b d i j : ℕ} {c e : ExecCost}
    (h : Charge b i c) (k : Charge d j e) : Charge (b+d) (i+j) (c.add e) := by
  unfold Charge at *
  simp only [ExecCost.add]
  omega

theorem descend
    (one : ∀ (j : ℕ) s H, 2 ≤ j → j < 824 → R j s H →
      SimRun im s (batchNode T j H) (allowance j)
        (fun t G c => R (j-1) t G ∧ Charge (quota j) 1935 c))
    {s : MachineState} {H : Heap} (n : ℕ) (hi : n ≤ 822) (v : R (n+1) s H) :
    SimRun im s (batchDown T n H) (budget n)
      (fun t G c => R 1 t G ∧ Charge (callsAt n) (1935*n) c) := by
  induction n generalizing s H with
  | zero =>
    rw [batchDown]
    refine (SimRun.of_steps_val H (Steps.refl (image := im) s)).conseq (Nat.zero_le _) ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨v,Nat.zero_le _,Nat.zero_le _⟩
  | succ n ih =>
    have head := one (n+2) _ _ (by omega) (by omega) v
    have add : budget (n+1) = allowance (n+2) + budget n := by
      unfold budget
      rw [Finset.sum_Ico_succ_top (show 2 ≤ n+2 by omega),Nat.add_comm]
    rw [batchDown,add]
    refine (SimRun.bind head (ideal₂ := batchDown T n)
      (P₂ := fun _ _ _ t G c => R 1 t G ∧ Charge (callsAt n) (1935*n) c)
      (m₂ := budget n) (fun _ _ _ st _ => ih (by omega) st.1)).conseq le_rfl ?_
    rintro _ _ _ ⟨_,_,_,_,⟨_,a⟩,_,⟨result,b⟩,_,rfl⟩ _
    refine ⟨result,?_⟩
    have count : callsAt (n+1) = quota (n+2) + callsAt n := by
      unfold callsAt
      rw [Finset.sum_Ico_succ_top (show 2 ≤ n+2 by omega),Nat.add_comm]
    rw [count,show 1935*(n+1) = 1935 + 1935*n by omega]
    exact a.add b

#print axioms Charge.add
#print axioms descend
end Alias29.U2752.Top.Mem.Meter
