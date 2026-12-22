import Uniform2754ChainRadiusProofForward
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


namespace Duty
abbrev Ticks := Mask → ℕ → ℕ → ℕ
def tickStack (scale : ℕ) (f : Ticks) : Stack :=
  fun m a s => (f m a s : ℚ) / scale

def IntegerChecks (i : Fin 3) (d : Fin 4) (g : Fin n → Status)
    (p : Paired.Pick (Fin n)) (incoming first : Bool) (scale : ℕ) (f : Ticks) :=
  ∀ m ∈ Paired.Duty.selected d incoming first,
    ∀ x : Bits 4, let l := Partial.due incoming d m
    ∀ a : Paired.Labeling l (Fin n), ∀ y : Paired.Choices g (Event.width i) 7 (stencil 7 x) (Paired.role a),
      p = pickBand g (Paired.picked y) →
      Paired.History2754Arrival.count g (Paired.picked y) < 26+l.card*2 →
      let r := Paired.picked y
      ∃ M : Mask → Summary8 → ℕ,
        (∀ v (x : Summary8), Reached (tenFrequency d g r) ten x → x.1 .count < 26 →
          priceRow (Event.width i) d m g r v x * scale ≤ (M v x : ℚ)) ∧
        forwardingTotal (tenFrequency d g r) M ≤ f m (Paired.tagOf l r) (Paired.stays r)

theorem integerStackBound [Fact _root_.Uniform2754.WarmReplay] (lim : n ≤ 28) (h : Tagged 7 g w)
    (hp : Paired.weight g (Event.width i) 7 p ≠ 0) {f : Ticks} {scale : ℕ}
    (hs : 0 < scale) (cert : IntegerChecks i d g p incoming first scale f) :
    terminalPanel (Event.width i) 26 d (netComputed guide i n d) incoming first g p ≤
      billEnd (Event.width i) w.k (Paired.load p) d incoming first (tickStack scale f) := by
  apply radiusStackBound lim h hp
  intro m hm
  refine ⟨fun _ _ => by unfold tickStack; positivity, ?_⟩
  intro x l a y eq low
  obtain ⟨M,pay,total⟩ := cert m hm x a y eq low
  refine le_trans (integerBound _ h.fit.ready scale hs M pay) ?_
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr total) (by positivity)

#print axioms integerStackBound
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
