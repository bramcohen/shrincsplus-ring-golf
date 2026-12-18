import Uniform2754SmallDueTrace
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open Duty
abbrev Stack := Mask → EndQuote
variable {p : Paired.Pick (Fin n)} {incoming first : Bool} {w : Window}

def EndChecks (choose : Guide) (i : Fin 3) (d : Fin 4) (g : Fin n → Status)
    (p : Paired.Pick (Fin n)) (incoming first : Bool) (F : Stack) :=
  ∀ m ∈ Duty.selected d incoming first,
    (∀ a s, 0 ≤ F m a s) ∧
    ∀ x : Bits 4, let l := Partial.due incoming d m
    ∀ a : Paired.Labeling l (Fin n), ∀ y : Paired.Choices g (Event.width i) 7 (stencil 7 x) (Paired.role a),
      p = pickBand g (Paired.picked y) →
      Paired.History2754Arrival.count g (Paired.picked y) < 26+l.card*2 →
      ∃ V : Price8 n, (∀ v S j, 0 ≤ V v S j) ∧ dutyReceipt choose i d m g (Paired.picked y) V ∧
        total8 (afterwards 7 g defer (Paired.picked y)) (Event.width i) V ≤
          F m (Paired.tagOf l (Paired.picked y)) (Paired.stays (Paired.picked y))

theorem dutyStackBound (lim : n ≤ 28) (fit : FullFits 7 g w) (dom : Paired.History2754Arrival.domain 7 g)
    (hp : Paired.weight g (Event.width i) 7 p ≠ 0) {F : Stack}
    (cert : EndChecks choose i d g p incoming first F) :
    terminalPanel (Event.width i) 26 d (netComputed choose i n d) incoming first g p ≤
      billEnd (Event.width i) w.k (Paired.load p) d incoming first F := by
  apply totalEnd fit hp (fun m h => (cert m h).1)
  intro m h x a y eq low
  obtain ⟨V,nn,pay,price⟩ := (cert m h).2 x a y eq low
  exact (receiptBound lim (Paired.History2754Arrival.next dom y) nn pay).trans price
#print axioms dutyStackBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
