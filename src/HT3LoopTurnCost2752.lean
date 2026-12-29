import HT3LoopIssueCost2752

/-! A turn costs at most eight ordinary instructions plus one lookup
for an output pointer. When the lookup misses, pass its cost to the
pending insertion at the HASH entry. -/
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

def pendingLookup (b : Word) (g : Layout) (s : MachineState) : Nat :=
  if s.pc = loc b 240 then 7*g.r+4 else 0

/-- The cursor may describe any output prefix. The two positions are
fixed by x29 and x31, independently of the flags stored so far. -/
def Allowance (b : Word) (g : Layout) (s : MachineState) (fuel : Nat) : Prop :=
  s.pc = loc b 351 ∨ ∃ xs i j, Cursor g s xs i j ∧ turns g i j ≤ fuel

theorem Allowance.atCursor (a : Allowance b g s fuel) (pc : s.pc ≠ loc b 351)
    (cur : Cursor g s xs i j) : turns g i j ≤ fuel := by
  obtain ⟨_,x,y,v,le⟩ := a.resolve_left pc
  have l := congrArg BitVec.toNat (v.left.symm.trans cur.left)
  have r := congrArg BitVec.toNat (v.right.symm.trans cur.right)
  have hi := g.left.2.2
  have top := g.right.2.2
  have := v.row
  have := v.col
  have := cur.row
  have := cur.col
  unfold TopBatch.Next.Layout.row at l
  unfold TopBatch.Next.Layout.col at r
  rw [small (by omega),small (by omega)] at l r
  have hx : x = i := by omega
  have hy : y = j := by omega
  rwa [hx,hy] at le

theorem turn_cost (code : Matched.Blocks im b)
    (pc : s.pc = loc b 324) (v : Live g p m n s xs i j) (run : Steps im s k k u)
    (a : Action g s xs i j ys k) (rest : History im b g p m n u ys t zs c)
    (le : turns g i j ≤ fuel+1) :
    Allowance b g u fuel ∧
    k + (7*g.r+8)*xs.length ≤ 8 + (7*g.r+8)*ys.length + pendingLookup b g u := by
  obtain ⟨_,_,turn⟩ := turn_replay code pc v run a rest
  have next (no : ∀ z, j < g.n → Query g s z i j → TopCombine.Skipped z g.r → False) :
      Allowance b g u fuel := by
    cases turn.dest with
    | again _ cur drop => exact .inr ⟨_,_,_,cur,by omega⟩
    | filter here => exact .inl here
    | matched _ more fresh =>
      obtain ⟨z,q,miss⟩ := fresh
      exact False.elim (no z more q miss)
  cases a with
  | last stop _ | reset stop _ => exact ⟨next (by intros; omega),by omega⟩
  | skip _ ne => exact ⟨next (fun _ _ q _ => ne q.equal),by omega⟩
  | @issue z more q miss =>
    obtain ⟨here,cur⟩ := issue_cursor code pc v.cur more q miss run
    have drop := TopBatch.Next.next_col (i := i) more
    refine ⟨.inr ⟨_,_,_,cur,by omega⟩,?_⟩
    rw [pendingLookup,if_pos here]
    have := (TopCombine.bounds z g.r).2
    omega
  | @reuse z l _ q lt _ hit =>
    refine ⟨next (fun _ _ r miss => (miss l lt).2 ((same_query q r l).1.mp hit)),?_⟩
    have := (TopCombine.bounds z l).2
    rw [TopBatch.Next.extend_length,Nat.mul_succ]
    split <;> omega

#print axioms Allowance.atCursor
#print axioms turn_cost
end Alias29.U2752.HT3.Loop
