import HT3LaunchLazyDispatch2752

/-! A composable execution rule for a lazy row. Bound all local steps
across repeated visits without charging any partner twice. -/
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

open Frames (capacity)
variable {m : Mode} {h : Hash} {s start u : MachineState}
  {seed : BitVec 128} {ra sp : Word} {a : Draw} {c : Nat → Nat}
  {k j n r : Nat}

/-- Keep caller charges separate so the search bound can be reused
regardless of the number of instructions between visits. -/
structure Bill where
  localSteps : Nat
  hits : Nat
  otherSteps : Nat
  otherBlocks : Nat

def Bill.steps (b : Bill) := b.localSteps + b.otherSteps
def Bill.blocks (b : Bill) := b.hits + b.otherBlocks
def Bill.more (b : Bill) (steps x y : Nat) : Bill :=
  ⟨b.localSteps+steps,b.hits+1,b.otherSteps+x,b.otherBlocks+y⟩

/-- A row open for another visit. j, n and r are the frame, initial
output count and initial remaining partner count. -/
structure Progress (m : Mode) (h : Hash) (s start u : MachineState) (j n r : Nat)
    (c : Nat → Nat) (a : Draw) (k : Nat) (b : Bill) : Prop where
  run : Runs m h start u b.steps (b.steps+147*b.blocks) b.blocks
  marks : ∀ q, Retained.Bank q → u.getMem q = start.getMem q
  inv : Inventory s u c
  ready : Arrival m u c a k
  frame : a.j = j
  length : c j = n+b.hits
  pending : a.remaining+b.hits ≤ r
  paid : b.localSteps + 4*a.remaining ≤ 4*r + (78+7*capacity j)*b.hits

variable {b : Bill}

theorem begin_row (inv : Inventory s u c) (d : Arrival m u c a k) (h : Hash) :
    Progress m h s u u a.j (c a.j) a.remaining c a k ⟨0,0,0,0⟩ :=
  ⟨LeafAll.steps (.refl _),fun _ _ => rfl,inv,d,rfl,rfl,le_rfl,by simp⟩

theorem Arrival.cost (d : Arrival m u c a k) : k ≤ 25 := by
  rcases d.fromPC with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide

/-- Execute the next visit. On a hit, any verified caller work
returning to this seek yields another Progress with a smaller suffix. -/
theorem Progress.advance (p : Progress m h s start u j n r c a k b)
    (loaded : Loaded m h seed ra sp s) :
    (∃ z steps, Stop m h s u z c a k steps ∧
      Runs m h start z (b.steps+steps) (b.steps+steps+147*b.blocks) b.blocks ∧
      (∀ q, Retained.Bank q → z.getMem q = start.getMem q) ∧
      b.localSteps+steps ≤ 30+4*r+(78+7*capacity j)*b.hits ∧
      b.hits ≤ r ∧ n+b.hits ≤ capacity j) ∨
    ∃ t steps i, Round m h s u t c a k steps 1 ∧
      Suspended m s t (bump c a.j 1) (a.next i) ∧
      (a.next i).remaining+i+1 = a.remaining ∧
      (∀ {z e x y}, Work m h s t z (bump c a.j 1) e a.j x y →
        z.pc = seek m → z.getReg .x4 = addr a.j → z.getReg .x7 = 0 →
        Progress m h s start z j n r e (a.next i) 25 (b.more steps x y)) := by
  have cost := p.ready.cost
  have paid := p.paid
  have len := p.length
  have rem := p.pending
  have eq := p.frame
  have hi := p.ready.hi
  have hi' : a.j < 824 := by omega
  have cap := (p.inv.lists _ p.ready.lo hi').bound
  rcases p.ready.dispatch p.inv loaded with ⟨z,steps,out⟩ | ⟨room,t,steps,trace⟩
  · have run := LeafAll.join p.run out.run
    rw [eq] at cap
    refine .inl ⟨z,steps,out,LeafAll.price_eq run rfl (by omega) rfl,
      fun q hq => (out.marks q hq).trans (p.marks q hq),?_,by omega,by omega⟩
    rcases out.result with ⟨_,price,_⟩|⟨_,price,_⟩ <;> omega
  obtain ⟨i,lt,_,_,count,next,upper⟩ := trace.suspend p.ready.toDemand p.inv room
  refine .inr ⟨t,steps,i,trace,next,count,?_⟩
  intro z e x y work pc frame mode
  have run := LeafAll.join (LeafAll.join p.run trace.run) work.run
  have current := work.length
  rw [bump,if_pos rfl] at current
  rw [eq] at current upper cap
  refine ⟨LeafAll.price_eq run ?_ ?_ ?_,
    fun q hq => (work.marks q hq).trans ((trace.marks q hq).trans (p.marks q hq)),
    work.inventory,next.reenter work pc frame mode,eq,?_,?_,?_⟩
  · simp only [Bill.steps,Bill.more]; omega
  · simp only [Bill.steps,Bill.blocks,Bill.more]; omega
  · simp only [Bill.blocks,Bill.more]; omega
  · simp only [Bill.more]; omega
  · simp only [Bill.more]; omega
  · simp only [Bill.more,Nat.mul_succ]; omega

#print axioms begin_row
#print axioms Arrival.cost
#print axioms Progress.advance
end Alias29.U2752.HT3.Launch.Group.Lazy
