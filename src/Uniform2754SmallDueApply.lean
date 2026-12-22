import Uniform2754SmallDueExact
import Uniform2754SmallDueCandidate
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
variable {z : Fin n → Run}
local notation "T" => afterwards 7 g defer r
def priceAt (i : Fin 3) (d : Fin 4) (g : Fin n → Status) (m : Mask)
    (r : Fin n → Choice) :=
  total8 (afterwards 7 g defer r) (Event.width i) (indexedPrice d m g r)

def Bounds (i : Fin 3) (d : Fin 4) (g : Fin n → Status)
    (p : Paired.Pick (Fin n)) (incoming first : Bool) (F : Stack) :=
  ∀ m ∈ Duty.selected d incoming first,
    (∀ a s, 0 ≤ F m a s) ∧
    ∀ x : Bits 4, let l := Partial.due incoming d m
    ∀ a : Paired.Labeling l (Fin n), ∀ y : Paired.Choices g (Event.width i) 7 (stencil 7 x) (Paired.role a),
      p = pickBand g (Paired.picked y) →
      Paired.History2754Arrival.count g (Paired.picked y) < 26+l.card*2 →
      priceAt i d g m (Paired.picked y) ≤
        F m (Paired.tagOf l (Paired.picked y)) (Paired.stays (Paired.picked y))

theorem toEnd {p : Paired.Pick (Fin n)} {incoming first : Bool} {F : Stack}
    (h : Bounds i d g p incoming first F) : EndCells guide i d g p incoming first F := by
  intro m hm
  refine ⟨(h m hm).1,?_⟩
  intro x l a y eq small
  exact ⟨indexedPrice d m g (Paired.picked y),fun _ _ _ => le_max_left _ _,
    indexedChecks i d m g (Paired.picked y),(h m hm).2 x a y eq small⟩

def numericAt (D : QuotesByLoad) (i : Fin 3) (n : ℕ)
    (d : Fin 4) (incoming first : Bool) (g : Fin n → Status) (w : Window) :=
  ∀ p, Paired.weight g (Event.width i) 7 p ≠ 0 →
    ∃ F : Stack, Bounds i d g p incoming first F ∧
      Paired.Duty.billEnd (Event.width i) w.k (Paired.load p) d incoming first F ≤
        D i n d incoming first w (Paired.load p false) (Paired.load p true)

def Numeric (D : QuotesByLoad) :=
  ∀ i n, 3 ≤ n → n ≤ 28 → ∀ d,
    (∀ incoming g w, Paired.Duty.LegalFits 7 g w → numericAt D i n d incoming false g w) ∧
    (∀ g, Well 7 g → numericAt D i n d false true g (Duty.start (detail 7 g)))

theorem closeCells {D : QuotesByLoad} (h : Numeric D) : cellsChecked guide D := by
  intro i n lo hi d
  obtain ⟨a,b⟩ := h i n lo hi d
  constructor
  · intro incoming g w fit p pos
    obtain ⟨F,c,e⟩ := a incoming g w fit p pos
    exact ⟨F,toEnd c,e⟩
  intro g fit p pos
  obtain ⟨F,c,e⟩ := b g fit p pos
  exact ⟨F,toEnd c,e⟩

theorem numericBill [Fact _root_.Uniform2754.WarmReplay] {D : QuotesByLoad} {outside : ℚ} (h : Numeric D)
    (rest : tableCost otherLayers * 10^6 ≤ outside) :
    smallBill deepRate ≤ (Bands.Cohorts.ChainRim.retainedPrice PackedRow.candidate (priceDue D) + outside) / 10^6 :=
  candidateBill (closeCells h) rest
#print axioms numericBill
