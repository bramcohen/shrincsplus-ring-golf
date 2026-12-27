import HT3LoopTurnCost2752

/-! Charge the lookup once per output pointer and the twin scan
once per fresh record. The latter sees the initial table plus all
previous fresh records, even when TWIN later filters them out. -/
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

def insertionCost (n fresh : Nat) :=
  (7*n+54)*fresh + 7*(fresh*(fresh-1)/2)

private theorem add_record (n f : Nat) :
    insertionCost n (1+f) = 7*n+54 + insertionCost (n+1) f := by
  have square : (f+1)*f = f*(f-1)+f+f := by
    cases f with
    | zero => rfl
    | succ k =>
      rw [Nat.succ_sub_one,Nat.succ_mul (k+1) (k+1),Nat.mul_succ (k+1) k]
  have tri : (f+1)*((f+1)-1)/2 = f*(f-1)/2+f := by
    rw [Nat.add_sub_cancel,square]
    omega
  rw [insertionCost,insertionCost,Nat.add_comm 1 f,Nat.mul_succ,tri,
    show 7*(n+1)+54 = (7*n+54)+7 by omega,Nat.add_mul (7*n+54) 7 f]
  omega

theorem History.allowance (tr : History im b g p m n s xs t ys c) :
    Allowance b g s (comparisons g) := by
  have start {x y : Nat} (cur : Cursor g s xs x y) : Allowance b g s (comparisons g) := by
    refine .inr ⟨_,_,_,cur,?_⟩
    have row := cur.row
    have le := Nat.mul_le_mul_left (g.n+1) (show g.m-1-x+1 ≤ g.m by omega)
    rw [Nat.mul_succ] at le
    unfold turns comparisons
    omega
  cases tr with
  | finish pc => exact .inl pc
  | turn _ live => exact start live.cur
  | insert _ live => exact start live.cur

/-- For a suffix starting at the HASH request, the lookup has
already happened. Include that amount on the left so the preceding
issue turn can spend the same pointer's allowance. -/
theorem History.amortized (tr : History im b g p m n s xs t ys c)
    (code : Matched.Blocks im b) (h : Bounds g p m) (ok : Allowance b g s fuel) :
    c.steps + (7*g.r+8)*xs.length + pendingLookup b g s ≤
      8*fuel + (7*g.r+16)*ys.length + insertionCost n c.blocks + 10 := by
  induction tr generalizing fuel with
  | @finish n s t xs pc ready =>
    have blank : pendingLookup b g s = 0 := by
      rw [pendingLookup,pc,if_neg]
      exact fun eq => absurd ((BitVec.add_right_inj b).mp eq) (by decide)
    have count := TopBatch.survivors_length xs
    simp only [blank,insertionCost,Nat.mul_zero,TopBatch.filterCost,TopBatch.price,
      TopBatch.endCost,Nat.add_mul]
    split <;> omega
  | @turn n i j k s u t xs ys zs c pc live run action rest ih =>
    have le := ok.atCursor (by
      rw [pc]
      exact fun eq => absurd ((BitVec.add_right_inj b).mp eq) (by decide)) live.cur
    have blank : pendingLookup b g s = 0 := by
      rw [pendingLookup,pc,if_neg]
      exact fun eq => absurd ((BitVec.add_right_inj b).mp eq) (by decide)
    cases fuel with
    | zero => have := live.cur.col; unfold turns at le; omega
    | succ f =>
      obtain ⟨next,price⟩ := turn_cost code pc live run action rest le
      have bound := ih next
      simp only [ExecCost.add,blank,Nat.zero_add]
      omega
  | @insert n i j k s u t xs ys c pc live _ _ _ _ saved cost _ ih =>
    have le := ok.atCursor (by
      rw [pc]
      exact fun eq => absurd ((BitVec.add_right_inj b).mp eq) (by decide)) live.cur
    have next : Allowance b g u fuel := by
      obtain ⟨_,_,_,_,dest⟩ := updated h live saved
      rcases dest with ⟨_,cur⟩|⟨here,_⟩
      · exact .inr ⟨_,_,_,cur,le⟩
      exact .inl here
    have bound := ih next
    rw [refresh_length,Nat.mul_succ] at bound
    obtain ⟨z,lt,charge⟩ := cost
    simp only [ExecCost.add,Nat.zero_add,add_record,pendingLookup,if_pos pc]
    unfold Matched.writeCost at charge
    split at charge <;> omega

#print axioms History.allowance
#print axioms History.amortized
end Alias29.U2752.HT3.Loop
