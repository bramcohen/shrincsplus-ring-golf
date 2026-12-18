import Uniform2754ChainRadiusProofTable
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

theorem combineTicks (prior : Bool) (g : Fin n → Status) (r : Fin n → Choice)
    (P : Bool → Mask → Summary8 → ℕ) (freq : Code → ℕ) :
    forwardingTotal freq (fun v x => P (overflow prior g r (x.1 .count)) v x) =
    forwardingTotal freq (selectTicks prior g r P false) +
    forwardingTotal freq (selectTicks prior g r P true) := by
  unfold forwardingTotal
  rw [←sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [←billAdd]
  apply congrArg (codesBill freq ten)
  funext x
  cases e : overflow prior g r (x.1 .count) <;> simp [selectTicks,e]

def SplitChecks (prior : Bool) (i : Fin 3) (d : Fin 4) (g : Fin n → Status)
    (p : Paired.Pick (Fin n)) (incoming first : Bool) (scale : ℕ) (f : Bool → Ticks) :=
  ∀ m ∈ Paired.Duty.selected d incoming first,
    ∀ x : Bits 4, let l := Partial.due incoming d m
    ∀ a : Paired.Labeling l (Fin n), ∀ y : Paired.Choices g (Event.width i) 7 (stencil 7 x) (Paired.role a),
      p = pickBand g (Paired.picked y) →
      Paired.History2754Arrival.count g (Paired.picked y) < 26+l.card*2 →
      let r := Paired.picked y
      ∃ M : Bool → Mask → Summary8 → ℕ,
        (∀ v (x : Summary8), Reached (tenFrequency d g r) ten x → x.1 .count < 26 →
          priceRow (Event.width i) d m g r v x * scale ≤ (M (overflow prior g r (x.1 .count)) v x : ℚ)) ∧
        ∀ side, forwardingTotal (tenFrequency d g r) (selectTicks prior g r M side) ≤ f side m (Paired.tagOf l r) (Paired.stays r)


theorem combineChecks {prior : Bool} {scale : ℕ} {f : Bool → Ticks}
    (cert : SplitChecks prior i d g p incoming first scale f) :
    IntegerChecks i d g p incoming first scale (f false + f true) := by
  intro m hm x l a y eq low
  obtain ⟨P,pay,price⟩ := cert m hm x a y eq low
  refine ⟨fun v z => P (overflow prior g (Paired.picked y) (z.1 .count)) v z,pay,?_⟩
  rw [combineTicks]
  exact Nat.add_le_add (price false) (price true)

#print axioms combineChecks
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
