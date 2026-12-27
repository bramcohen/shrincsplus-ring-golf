import HT3LoopHistoryCost2752

/-! A nonroot combination pays for the COMPLETE lookup only on
emitted pointers. The length is measured before the stable filter.
All bounds apply to an existing batch witness and its actual cost. -/
namespace Alias29.U2752.HT3.Loop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items w small filterCost)
open TopBatch.Next (Action Query Cursor turns)
open TopCombine (loc)
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 1450000

variable {im : Image} {b : Word} {s t u v : MachineState} {g : Layout}
variable {p m n i j k fuel : Nat} {xs ys zs : Items} {c : ExecCost}

theorem insertionCost_le {fresh cap : Nat} (le : fresh ≤ cap) (r : Nat) :
    insertionCost r fresh ≤ (7*(r+cap)+47)*fresh := by
  cases fresh with
  | zero => simp [insertionCost]
  | succ k =>
    have hi := Nat.mul_le_mul_right (k+1) (show 7*r+54+7*k ≤ 7*(r+cap)+47 by omega)
    rw [Nat.add_mul (7*r+54) (7*k) (k+1),Nat.mul_assoc 7 k (k+1)] at hi
    rw [insertionCost,Nat.succ_sub_one,Nat.mul_comm (k+1) k]
    omega

/-- The twin scan at insertion number i visits at most g.r+i records. -/
theorem Batch.amortized_exact (batch : Batch im b g p m s t ys c)
    (code : Matched.Blocks im b) (h : Bounds g p m) :
    c.steps ≤ setup g + 8*comparisons g + (7*g.r+16)*ys.length +
      insertionCost g.r c.blocks + 10 := by
  obtain ⟨_,_,_,tr,rfl⟩ := batch.trace
  have bound := tr.amortized code h tr.allowance
  simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at bound
  simp only [ExecCost.add,Nat.zero_add]
  omega

theorem Batch.amortized (batch : Batch im b g p m s t ys c)
    (code : Matched.Blocks im b) (h : Input g p m s) :
    c.steps ≤ setup g + 8*comparisons g + (7*g.r+16)*ys.length +
      (7*(g.r+g.cap)+47)*c.blocks + 10 := by
  have exactCost := batch.amortized_exact code h.toBounds
  have linear := insertionCost_le batch.blocks g.r
  omega

def amortizedBudget (g : Layout) (fresh : Nat) :=
  setup g + 8*comparisons g + (7*g.r+16)*g.cap + (7*(g.r+g.cap)+47)*fresh + 10

theorem Batch.amortized_cap (batch : Batch im b g p m s t ys c)
    (code : Matched.Blocks im b) (h : Input g p m s) :
    c.steps ≤ amortizedBudget g c.blocks := by
  have price := batch.amortized code h
  have pointer := Nat.mul_le_mul_left (7*g.r+16) batch.size
  unfold amortizedBudget
  omega

#print axioms insertionCost_le
#print axioms Batch.amortized_exact
#print axioms Batch.amortized
#print axioms Batch.amortized_cap
end Alias29.U2752.HT3.Loop
