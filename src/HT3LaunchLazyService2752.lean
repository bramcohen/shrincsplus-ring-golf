import HT3LaunchLazyPersistent2752

/-! A single bottom request from seek. Count all appended tips and
pairs, and preserve the pending cursor of any disjoint bottom frame. -/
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
variable {m : Mode} {h : Hash} {s u t z : MachineState} {seed : BitVec 128} {ra sp : Word}
  {a : Draw} {c d e : Nat → Nat} {i j k x y n draws pairs : Nat}

def vacancies (c : Nat → Nat) (j : Nat) := 10 - (c (2*j) + c (2*j+1))

theorem free_eq (c : Nat → Nat) (a : Draw) : free c a = vacancies c a.j := by
  cases side : a.right <;> simp [free,vacancies,Draw.child,Draw.sibling,side,Nat.add_comm]

def Away (j i : Nat) := i < 824 ∧ i ≠ j ∧ i ≠ 2*j ∧ i ≠ 2*j+1

theorem Away.outside (p : Away a.j i) : Outside a i := by
  obtain ⟨top,ne,l,r⟩ := p
  cases side : a.right <;> simp [Outside,Draw.child,Draw.sibling,side,top,ne,l,r]

structure Service (m : Mode) (h : Hash) (s u z : MachineState) (c d : Nat → Nat)
    (j n draws pairs : Nat) : Prop where
  lo : 206 ≤ j
  hi : j < 412
  work : ∀ i, Away j i → Work m h s u z c d i n (draws+pairs)
  fuel : vacancies d j + draws = vacancies c j
  length : d j = c j + pairs
  price : n ≤ 160*draws + 68 + 117*pairs
  upper : n ≤ 1739
  result : BottomExit m s z d j pairs

/-- Prefix a fresh series of draws with the exhaustion of a saved
suffix, or with an empty trace if CUR was already clear. -/
theorem Finished.extend (b : Finished m h s t z c d a n draws pairs)
    (lo : 206 ≤ a.j) (hi : a.j < 412) (out : BottomExit m s z d a.j pairs)
    (pre : ∀ i, Away a.j i → Work m h s u t c c i x 0)
    (short : x ≤ 46) (used : x = 0 ∨ vacancies c a.j ≤ 9) :
    Service m h s u z c d a.j (x+n) draws pairs := by
  have fuel := b.fuel
  rw [free_eq,free_eq] at fuel
  have total : vacancies c a.j ≤ 10 := Nat.sub_le _ _
  have cost := b.cost
  refine ⟨lo,hi,?_,fuel,b.length,?_,?_,out⟩
  · intro i away
    simpa only [Nat.zero_add] using (pre i away).trans (b.work i away.outside)
  · split at cost <;> omega
  · split at cost <;> omega

theorem Service.bound (p : Service m h s u z c d j n draws pairs) :
    Runs m h u z n (n+147*(draws+pairs)) (draws+pairs) ∧ Inventory s z d ∧
    (∀ q, Retained.Bank q → z.getMem q = u.getMem q) ∧
    draws+pairs ≤ 11 ∧ n+147*(draws+pairs) ≤ 3356 := by
  have lo := p.lo
  have w := p.work 1 (by unfold Away; omega)
  have fuel := p.fuel
  have total : vacancies c j ≤ 10 := Nat.sub_le _ _
  have cost := p.upper
  refine ⟨w.run,w.inventory,w.marks,?_⟩
  rcases p.result with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega

theorem Service.aside (p : Service m h s u z c d j n draws pairs)
    (lo : 206 ≤ i) (hi : i < 412) (ne : i ≠ j) :
    Aside m h s u z c d i n (draws+pairs) := by
  have low := p.lo
  have high := p.hi
  exact ⟨p.work i (by unfold Away; omega),
    (p.work (2*i) (by unfold Away; omega)).length,
    (p.work (2*i+1) (by unfold Away; omega)).length⟩

#print axioms free_eq
#print axioms Away.outside
#print axioms Finished.extend
#print axioms Service.bound
#print axioms Service.aside
end Alias29.U2752.HT3.Launch.Group.Lazy
