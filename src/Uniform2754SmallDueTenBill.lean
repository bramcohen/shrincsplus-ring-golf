import Uniform2754SmallDueCodes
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

open PackedRow
namespace Duty
open Wide.History2754.Draws
def TenChecks (i : Fin 3) (d : Fin 4) (g : Fin n → Status)
    (p : Paired.Pick (Fin n)) (incoming first : Bool) (F : Stack) :=
  (∀ m ∈ Paired.Duty.selected d incoming first,∀ a s, 0 ≤ F m a s) ∧
  (∀ m ∈ Paired.Duty.selected d incoming first,∀ x : Bits 4,
      let l := Partial.due incoming d m
      ∀ a : Paired.Labeling l (Fin n), ∀ y : Paired.Choices g (Event.width i) 7 (stencil 7 x) (Paired.role a),
      p = pickBand g (Paired.picked y) →
      Paired.History2754Arrival.count g (Paired.picked y) < 26+l.card*2 →
      ∀ bs,Represents i d g (Paired.picked y) bs → bs.length ≤ 10 →
        entryCost i d m g (Paired.picked y) bs ≤
          F m (Paired.tagOf l (Paired.picked y)) (Paired.stays (Paired.picked y)))

theorem tenBounds (dom : Paired.History2754Arrival.domain 7 g) {p : Paired.Pick (Fin n)} {incoming first : Bool} {F : Stack}
    (pos : ∀ m ∈ Paired.Duty.selected d incoming first,∀ a s, 0 ≤ F m a s)
    (cost : ∀ m ∈ Paired.Duty.selected d incoming first,∀ x : Bits 4,
      let l := Partial.due incoming d m
      ∀ a : Paired.Labeling l (Fin n), ∀ y : Paired.Choices g (Event.width i) 7 (stencil 7 x) (Paired.role a),
      p = pickBand g (Paired.picked y) →
      Paired.History2754Arrival.count g (Paired.picked y) < 26+l.card*2 →
      ∀ bs,Represents i d g (Paired.picked y) bs → bs.length ≤ 10 →
        entryCost i d m g (Paired.picked y) bs ≤
          F m (Paired.tagOf l (Paired.picked y)) (Paired.stays (Paired.picked y))) :
    Bounds i d g p incoming first F := by
  intro m hm
  refine ⟨pos m hm,?_⟩
  intro x l a y eq small
  obtain ⟨bs,h,len⟩ := smallKeys (r:=Paired.picked y) (Event.width i) d dom
  have price : priceAt i d g m (Paired.picked y) = entryCost i d m g (Paired.picked y) bs :=
    billSum _ _ h
  exact price.le.trans (cost m hm x a y eq small bs h len)
def tenAt (D : QuotesByLoad) (i : Fin 3) (n : ℕ)
    (d : Fin 4) (incoming first : Bool) (g : Fin n → Status) (w : Window) :=
  ∀ p, Paired.weight g (Event.width i) 7 p ≠ 0 →
    ∃ F : Stack, TenChecks i d g p incoming first F ∧
      Paired.Duty.billEnd (Event.width i) w.k (Paired.load p) d incoming first F ≤
        D i n d incoming first w (Paired.load p false) (Paired.load p true)

def Ten (D : QuotesByLoad) :=
  ∀ i n, 3 ≤ n → n ≤ 28 → ∀ d,
    (∀ incoming g w, Paired.Duty.LegalFits 7 g w → tenAt D i n d incoming false g w) ∧
    (∀ g, Well 7 g → tenAt D i n d false true g (Duty.start (detail 7 g)))


theorem toNumeric {D : QuotesByLoad} (h : Ten D) : Numeric D := by
  intro i n lo hi d
  obtain ⟨a,b⟩ := h i n lo hi d
  constructor
  · intro incoming g w fit p pos
    obtain ⟨F,c,e⟩ := a incoming g w fit p pos
    exact ⟨F,tenBounds fit.ready c.1 c.2,e⟩
  intro g fit p pos
  obtain ⟨F,c,e⟩ := b g fit p pos
  exact ⟨F,tenBounds fit.ready c.1 c.2,e⟩

theorem tenBill [Fact _root_.Uniform2754.WarmReplay] {D : QuotesByLoad} {outside : ℚ} (h : Ten D)
    (rest : tableCost otherLayers * 10^6 ≤ outside) :
    smallBill deepRate ≤ (Bands.Cohorts.ChainRim.retainedPrice PackedRow.candidate (priceDue D) + outside) / 10^6 :=
  numericBill (toNumeric h) rest
#print axioms tenBill
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
