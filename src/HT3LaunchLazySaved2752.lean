import HT3LaunchLazyService2752

/-! Execution from a saved cursor. The old partner suffix costs at
most 46 ordinary steps on exhaustion and a hit needs at most 185 steps. -/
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

theorem bottom_cap (lo : 206 ≤ j) (hi : j < 412) : capacity j ≤ 14 := by
  unfold capacity Uniform2752.Top.cap Uniform2752.Top.row
  split_ifs <;> first | decide | omega

theorem Demand.short (p : Demand u c a) (lo : 206 ≤ a.j)
    (used : 0 < a.seen) (inv : Inventory s u c) :
    a.remaining ≤ 4 ∧ vacancies c a.j ≤ 8 := by
  obtain ⟨_,_,low,high⟩ := p.children
  have tip : 412 ≤ a.sibling := by unfold Draw.sibling; split <;> omega
  have bound := (inv.lists _ low high).bound
  rw [tip_size tip] at bound
  have prev := p.seen
  have partners := p.partners
  have draw := p.draw
  rw [← free_eq c a,free,Draw.remaining]
  omega

theorem Round.saved_hit (b : Round m h s u z c a 25 n 1)
    (p : Demand u c a) (lo : 206 ≤ a.j) (room : c a.j < capacity a.j)
    (balanced : Balanced c a) (used : 0 < a.seen) (inv : Inventory s u c) :
    Service m h s u z c (bump c a.j 1) a.j n 0 1 := by
  obtain ⟨i,lt,_,_,_,park,price⟩ := b.suspend p inv room
  have fuel := (p.short lo used inv).1
  have cap := bottom_cap lo p.hi
  have cost : n ≤ 185 := by omega
  refine ⟨lo,p.hi,fun _ away => b.work p inv room away.1 away.2.1,
    ?_,by rw [bump,if_pos rfl],cost,by omega,
    .inr ⟨rfl,a.next i,rfl,park,balanced.next p.lo i,Nat.zero_lt_succ _⟩⟩
  simp only [vacancies,bump,if_neg (show 2*a.j ≠ a.j by omega),
    if_neg (show 2*a.j+1 ≠ a.j by omega),Nat.add_zero]

theorem Arrival.saved (p : Arrival m u c a 25) (lo : 206 ≤ a.j)
    (room : c a.j < capacity a.j) (balanced : Balanced c a) (used : 0 < a.seen)
    (inv : Inventory s u c) (r : Loaded m h seed ra sp s) :
    ∃ z d n draws pairs, Service m h s u z c d a.j n draws pairs := by
  have entry := p.entry inv r room
  obtain ⟨t,x,b,out⟩ := entry.run (p.layout inv) r inv.live saved_link
    (inv.output p.lo p.hi room)
  have scan : Round m h s u t c a 25 x b := out
  rcases scan.result with ⟨rfl,price,miss,_⟩ | ⟨rfl,_⟩
  · have next := balanced.turn p.toDemand room miss
    have pre (i : Nat) (safe : Away a.j i) : Work m h s u t c c i x 0 := by
      have w := scan.work p.toDemand inv room safe.1 safe.2.1
      rw [bump.zero] at w
      exact w
    have state := (pre 1 (by unfold Away; omega)).inventory
    obtain ⟨z,d,n,draws,pairs,done,exit⟩ := next.persistent lo state r
    obtain ⟨short,left⟩ := p.short lo used inv
    exact ⟨z,d,_,_,_,done.extend lo p.hi exit pre (by omega) (.inr (Nat.le.step left))⟩
  exact ⟨t,_,_,_,_,scan.saved_hit p.toDemand lo room balanced used inv⟩

#print axioms bottom_cap
#print axioms Demand.short
#print axioms Round.saved_hit
#print axioms Arrival.saved
end Alias29.U2752.HT3.Launch.Group.Lazy
