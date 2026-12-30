import Uniform2752LargeFirstReadTransportRows
import Uniform2752LargeFirstReadEdgeRoot
import Uniform2752RetainedSelection
import Uniform2752RetainedLocal

/-! The remaining numerical transport bounds at width 32 and load 29.
The first-root charge includes the guard correction. The separate near
allowance covers the one possible immediate exit. All prices here are
numerators before the final division by 2048. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open Retained
namespace Board

def nearReserve (b : Bool) (j : ℕ) (g : Bool) (s : ℕ) : ℚ :=
  (if j+12 ≤ s ∧ s ≤ j + (if b then 13 else 17) then 1 else 0) +
  (if g ∧ j+11 ≤ s ∧ s ≤ j + (if b then 12 else 16) then 3 else 0)

def wireBill (e j : ℕ) (b : Bool) (s l f : ℕ) (g : Bool) : ℚ :=
  Retained.Local.basicPrice 32 29 s + (Retained.Local.exitPrice 32 e s g : ℚ) +
    nearReserve b j g s + rootRate b j g s + (wireCost e j b s l f g : ℚ) / 2^25

structure TransportSpec (e j : ℕ) (b : Bool) : Prop where
  ordinary : ∀ s, 6 ≤ s → s ≤ 45 →
    wireBill e j b s (s/4) 7 false ≤ (Recorded.dated e j b s : ℚ) / 32
  arrival : ∀ s, 6 ≤ s → s < 44 → ∀ i : Fin 4,
    wireBill e j b s (s/4) (2*i.val+1) false ≤ ((Recorded.price e j b).arrive i s : ℚ) / 32
  guard : ∀ up : Bool, wireBill e j b 44 11 (if up then 7 else 3) true ≤
    ((Recorded.price e j b).guard up : ℚ)

end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
