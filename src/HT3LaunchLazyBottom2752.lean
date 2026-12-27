import HT3LaunchLazyVisit2752

/-! Finish any bottom-level request by induction on the remaining
tip slots. The count drops even if no partner has the drawn label. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits divisor)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s u t z : MachineState} {seed : BitVec 128} {ra sp : Word}
  {a : Draw} {c d : Nat → Nat} {x y n draws pairs : Nat}

theorem free_turn (c : Nat → Nat) (a : Draw) : free c a.otherSide = free c a := by
  rw [free,a.turn.1,a.turn.2.1,Nat.add_comm,free]

/-- A bottom join with a free output slot returns one pair to its
caller or reaches the full branch at a tip. draws counts only tip calls. -/
structure Finished (m : Mode) (h : Hash) (s u z : MachineState) (c d : Nat → Nat)
    (a : Draw) (n draws pairs : Nat) : Prop where
  work : ∀ i, Outside a i → Work m h s u z c d i n (draws+pairs)
  fuel : free d a + draws = free c a
  length : d a.j = c a.j+pairs
  cost : n ≤ 160*draws + (if pairs = 0 then 22 else 139)
  result :
    (pairs = 0 ∧ ∃ i, (i = a.child ∨ i = a.sibling) ∧ d i = 5 ∧
      z.pc = loc (seek m) 159 ∧ z.getReg .x4 = addr i) ∨
    (pairs = 1 ∧ ∃ row, row.j = a.j ∧ Suspended m s z d row)

theorem Visit.finish (v : Visit m h s u t z c a x y 1) (ask : Asking m u c a) :
    Finished m h s u z c (post c a 1) a (x+y) 1 1 := by
  obtain ⟨lt,_,gt,_⟩ := ask.nodes
  have fuel := v.fuel
  rw [free_turn] at fuel
  have cost := v.cost
  obtain ⟨_,i,_,_,_,suspended⟩ := v.result.resolve_left (fun h => by have := h.1; omega)
  refine ⟨v.work,?_,?_,by simp; omega,.inr ⟨rfl,a.next i,rfl,suspended⟩⟩
  · simpa only [free,post,bump,if_neg (ne_of_gt lt),if_neg (ne_of_gt gt),Nat.add_zero] using fuel
  · simp [post,bump,ne_of_lt lt]

theorem Visit.prepend (v : Visit m h s u t z c a x y 0) (ask : Asking m u c a)
    {f : MachineState} (tail : Finished m h s z f (bump c a.child 1) d a.otherSide n draws pairs) :
    Finished m h s u f c d a (x+y+n) (1+draws) pairs := by
  have fuel := v.fuel
  have used := tail.fuel
  rw [free_turn d] at used
  have cost := v.cost
  have price := tail.cost
  refine ⟨?_,by omega,?_,by omega,?_⟩
  · intro i away
    have front := v.work i away
    rw [post,bump.zero] at front
    have run := front.trans (tail.work i away.flip)
    rw [Nat.add_zero,← Nat.add_assoc] at run
    exact run
  · have len : d a.j = bump c a.child 1 a.j + pairs := tail.length
    rw [bump,if_neg (ne_of_lt ask.nodes.1),Nat.add_zero] at len
    exact len
  rcases tail.result with ⟨none,i,sib,full,pc,frame⟩ | ⟨one,row,idx,saved⟩
  · rw [a.turn.1,a.turn.2.1] at sib
    exact .inl ⟨none,i,sib.symm,full,pc,frame⟩
  exact .inr ⟨one,row,idx,saved⟩

theorem Asking.bottom {u : MachineState} {c : Nat → Nat} {a : Draw}
    (ask : Asking m u c a) (lo : 206 ≤ a.j) (inv : Inventory s u c)
    (r : Loaded m h seed ra sp s) :
    ∃ z d n draws pairs, Finished m h s u z c d a n draws pairs := by
  rcases ask.pick lo inv r with ⟨full,z,run,keep,here,frame⟩ | ⟨t,x,p⟩
  · exact ⟨z,c,22,0,0,fun _ _ => Work.ordinary inv run keep,rfl,rfl,by decide,
      .inl ⟨rfl,a.child,.inl rfl,full,here,frame⟩⟩
  obtain ⟨z,y,b,v⟩ := p.visit ask lo inv r
  rcases v.result with ⟨rfl,_,next⟩ | ⟨rfl,_⟩
  · have advance := v.work 1 ask.root
    rw [post,bump.zero] at advance
    have fuel := v.fuel
    obtain ⟨f,d,n,draws,pairs,out⟩ := next.bottom lo advance.inventory r
    exact ⟨f,d,_,_,pairs,v.prepend ask out⟩
  exact ⟨z,_,_,1,1,v.finish ask⟩
termination_by free c a
decreasing_by omega

theorem Finished.bound (out : Finished m h s u z c d a n draws pairs) (ask : Asking m u c a) :
    Runs m h u z n (n+147*(draws+pairs)) (draws+pairs) ∧ Inventory s z d ∧
    (∀ q, Retained.Bank q → z.getMem q = u.getMem q) ∧ draws+pairs ≤ free c a+1 ∧
    n ≤ 160*free c a+139 ∧ draws+pairs ≤ 11 ∧ n ≤ 1739 ∧ n+147*(draws+pairs) ≤ 3356 := by
  have work := out.work 1 ask.root
  have fuel := out.fuel
  have cost := out.cost
  have total : free c a ≤ 10 := Nat.sub_le _ _
  refine ⟨work.run,work.inventory,work.marks,?_⟩
  rcases out.result with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp at cost <;> omega

#print axioms free_turn
#print axioms Visit.finish
#print axioms Visit.prepend
#print axioms Asking.bottom
#print axioms Finished.bound
end Alias29.U2752.HT3.Launch.Group.Lazy
