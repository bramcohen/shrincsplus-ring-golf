import HT3LaunchLazySaved2752
import HT3LaunchRoundExhaustedState
import HT3LaunchSavedHitState

/-! Statement and proofs; built by the lead before landing.

The saved scan after an arrival either runs a short disjoint work prefix and asks on the opposite side, or serves one pair; both keep the caller state of the launch. -/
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
variable {m : Mode} {h : Hash} {s : MachineState} {seed : BitVec 128} {ra sp : Word}

theorem Arrival.saved_state {entry u : MachineState} {c : Nat → Nat} {a : Draw}
    (p : Arrival m u c a 25) (lo : 206 ≤ a.j) (room : c a.j < capacity a.j)
    (balanced : Balanced c a) (used : 0 < a.seen) (inv : Inventory s u c)
    (r : Loaded m h seed ra sp s) (state : CallerState entry u) :
    (∃ t x, x ≤ 46 ∧ Asking m t c a.otherSide ∧ (∀ i, Away a.j i → Work m h s u t c c i x 0) ∧
      CallerState entry t) ∨
    (∃ t n, Service m h s u t c (bump c a.j 1) a.j n 0 1 ∧ CallerState entry t) := by
  have entry := p.entry inv r room
  obtain ⟨t,x,b,out⟩ := entry.run (p.layout inv) r inv.live saved_link
    (inv.output p.lo p.hi room)
  have scan : Round m h s u t c a 25 x b := out
  rcases scan.result with ⟨rfl,price,miss,_⟩ | ⟨rfl,_⟩
  · obtain ⟨short,left⟩ := p.short lo used inv
    obtain ⟨ask,state',pre⟩ := scan.exhausted_state p.toDemand balanced inv room state
    exact .inl ⟨t,x,by omega,ask,pre,state'⟩
  · obtain ⟨sv,state'⟩ := scan.saved_hit_state p.toDemand lo room balanced used inv state
    exact .inr ⟨t,_,sv,state'⟩

#print axioms Arrival.saved_state
end Alias29.U2752.HT3.Launch.Group.Lazy
