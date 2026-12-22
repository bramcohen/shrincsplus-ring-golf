import Uniform2754ChainRadiusProof
import Uniform2754ChainRadiusProofPalette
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

variable {p : Paired.Pick (Fin n)} {incoming first : Bool} {w : Window}

def RadiusChecks (i : Fin 3) (d : Fin 4) (g : Fin n → Status)
    (p : Paired.Pick (Fin n)) (incoming first : Bool) (F : Stack) :=
  ∀ m ∈ Duty.selected d incoming first,
    (∀ a s, 0 ≤ F m a s) ∧
    ∀ x : Bits 4, let l := Partial.due incoming d m
    ∀ a : Paired.Labeling l (Fin n), ∀ y : Paired.Choices g (Event.width i) 7 (stencil 7 x) (Paired.role a),
      p = pickBand g (Paired.picked y) →
      Paired.History2754Arrival.count g (Paired.picked y) < 26+l.card*2 →
      let V := Duty.radiusPrice d m g (Paired.picked y);
        total8 (afterwards 7 g defer (Paired.picked y)) (Event.width i) V ≤
          F m (Paired.tagOf l (Paired.picked y)) (Paired.stays (Paired.picked y))

theorem radiusStackBound [Fact _root_.Uniform2754.WarmReplay] (lim : n ≤ 28) (h : Tagged 7 g w)
    (hp : Paired.weight g (Event.width i) 7 p ≠ 0) {F : Stack}
    (cert : RadiusChecks i d g p incoming first F) :
    terminalPanel (Event.width i) 26 d (netComputed guide i n d) incoming first g p ≤
      billEnd (Event.width i) w.k (Paired.load p) d incoming first F := by

  apply dutyStackBound lim h.fit.toFullFits h.fit.ready hp
  intro m hm
  refine ⟨(cert m hm).1, ?_⟩
  intro x l a y eq low
  exact ⟨Duty.radiusPrice d m g (Paired.picked y), fun _ _ _ => le_max_left _ _,
    Duty.radiusReceipt lim h.fit.ready (Paired.History2754Arrival.next h.fit.ready y),
    (cert m hm).2 x a y eq low⟩

#print axioms radiusStackBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
