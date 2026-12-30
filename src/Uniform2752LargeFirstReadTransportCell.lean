import Uniform2752LargeFirstReadTransportLeg

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open Contacts.Sieve.Columns Contacts.Sieve.Columns.Fanout Retained
namespace Board

open Donor Fanout

def pointLeg (v : Interval) (y : ℕ × ℕ) := leg (atPoint y.1 y.2) v

theorem cell_delta (w : Path) (v : Interval) (s : ℕ) (k : Key)
    (valid : k ∈ Refresh.retainedPool s) :
    2048 * (pointLeg v (cellPoint w s k)).delta ≤
      Fanout.entry (v.start-s) ((wireTarget w).relative v.start v.src (v.start-s)) k := by
  let d := pointLeg v (cellPoint w s k)
  by_cases nz : d.delta = 0
  · change 2048 * d.delta ≤ _
    rw [nz,mul_zero]
    exact entry_nonneg ..
  obtain ⟨a,b,h⟩ := d.support nz
  change s+2+k.1.val < v.start at a
  change v.start ≤ s+2+k.1.val+10 at b
  have lag : d.lag = v.start-(s+2+k.1.val) := rfl
  have reach : Geometry.reaches (cellPoint w s k).2 d.lag v.src := fiber_reach h
  have hit := Fanout.reachable reach (cell_origin w s k)
  have loc : Fanout.hit d.lag k.2.val ((wireTarget w).relative v.start v.src (v.start-s)) := by
    unfold Contacts.Sieve.Columns.Target.relative
    rw [show v.start-(v.start-s) = s by omega,
      show v.start-s-2 = k.1.val + d.lag by omega]
    exact hit
  have ok : k.2.val ≤ 2^k.1.val := (mem_filter.mp valid).2.1
  change 2048 * d.delta ≤ _
  rw [scaled_delta d nz,Fanout.entry]
  rw [show v.start-s-(k.1.val+2) = d.lag by omega,
    if_pos ⟨ok,by omega,by omega,loc⟩]

theorem port_delta (w : Path) (v : Interval) (s : ℕ) (g : Bool)
    (lo : (if g then 9 else 10 : ℕ) ≤ v.start-s) (p : Port) (hp : openPort s p) :
    2048 * (pointLeg v (portPoint w s p)).delta ≤
      Fanout.factor g (v.start-s) ((wireTarget w).relative v.start v.src (v.start-s)) p := by
  rcases p with (_|_)|k
  · exact direct_delta (pointLeg v (portPoint w s (.inl false))) g (v.start-s) rfl lo
  · refine outer_delta (pointLeg v (portPoint w s (.inl true))) g (v.start-s) ?_ lo
    change v.start-(s+1) = v.start-s-1
    omega
  exact cell_delta w v s k hp

#print axioms cell_delta
#print axioms port_delta
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
