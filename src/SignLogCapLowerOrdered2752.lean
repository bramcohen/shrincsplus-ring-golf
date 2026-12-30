import SignLogCapLowerForest2752
import SignLogCapLowerBounds2752
import SignLogCapLowerSweepResume2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route (depth)
open Uniform2752.Digest (Place)
open LowerFrames (seekPC)
open LogHeads.FreshDraw (RootState drawChild peerChild child_return_fresh_scan)
open LogHeads.Append (pointer)
open LogHeads.Scan (Suffix saved firstSlot label)
open TopSeek (loc first Kept)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

open LowerFrames (w)
variable {l : Layer} {s t : MachineState} {a : Account} {i j k step r v : ℕ}

structure Drawn (l : Layer) (a : Account) (i j k step : ℕ) : Prop where
  draw : k = 2*i + step%2
  peer : j = 2*i + 1 - step%2
  lt : step/2 < a.len k

theorem Drawn.both (d : Drawn l a i j k step) {x : Word} (hx : Occupied l a j x) :
    Both l a i (order (w (step%2)) (record l k (step/2)) x) := by
  have y : Occupied l a k (record l k (step/2)) := ⟨_,d.lt,rfl⟩
  have := d.draw
  have := d.peer
  rcases show step%2 = 0 ∨ step%2 = 1 by omega with e|e
  · rw [e]
    change Both l a i (record l k (step/2),x)
    unfold Both
    rw [show 2*i = k by omega,show k+1 = j by omega]
    exact ⟨y,hx⟩
  · rw [e]
    change Both l a i (x,record l k (step/2))
    unfold Both
    rw [show 2*i+1 = k by omega,show 2*i = j by omega]
    exact ⟨hx,y⟩

theorem Forest.trail (f : Forest l a s) (p : Place) (d : Drawn l a 1 j k step) :
    ∀ x, live l j (a.len j) x → Linked p l s (depth p l)
      (order (w (step%2)) (record l k (step/2)) x) :=
  fun _ hx => f.linked p (d.both hx)

theorem Drawn.pair (d : Drawn l a i j k step) (b : Bounds l j k step r s)
    (lim : r+v ≤ a.len j) (pos : 0 < v)
    (left : t.getReg .x17 = (if s.getReg .x14 != 0 then record l j (r+v-1)
                        else record l k (step/2)))
    (right : t.getReg .x18 = (if s.getReg .x14 != 0 then record l k (step/2)
                        else record l j (r+v-1))) :
    Both l a i (t.getReg .x17,t.getReg .x18) := by
  have ok := d.both (x := record l j (r+v-1)) ⟨r+v-1,by omega,rfl⟩
  rw [left,right,b.parity]
  rcases show step%2 = 0 ∨ step%2 = 1 by omega with e|e <;>
    rw [e] at ok ⊢ <;> exact ok

#print axioms Forest.trail
#print axioms Drawn.pair
end Alias29.U2752.LogHeap.Meter
