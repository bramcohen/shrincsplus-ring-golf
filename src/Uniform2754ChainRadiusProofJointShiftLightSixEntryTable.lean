import Uniform2754ChainRadiusProofJointShiftLightSixEntryMono

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
set_option exponentiation.threshold 1500000
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)
namespace Reuse
open Forward
local notation "Evt" => Fin 11 → Marked → ℚ
local notation "MaxEvt" => Fin 11 → ℕ → ℚ
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)
open Paired.Duty.Numeric
open _root_.AgeWords
open Paired.RapidRank
namespace Later


open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid validated)

open WideFinal
namespace Six

namespace TaggedOK
open WideFinal.SmallLane
/-- A table supplied by the data owner, indexed by k, e, l and off.
    Only feasible cells need proofs. Each cell is shared across widths
    and the three choices of yellow population. -/
abbrev EntryPrices := ℕ → ℕ → ℕ → Bool → ℕ

def PriceSlice (q : ℕ) (Z : WideFinal.SmallLane.Panel) (B : EntryPrices)
    (k : Fin (q-1)) : Prop :=
  ∀ l : Fin (q-1-k.val), ∀ e : Fin (q-1-k.val-l.val), ∀ off : Bool,
    panelPrice Z k.val e.val l.val off ≤ B k.val e.val l.val off

def pricedTotal (q : ℕ) (B : EntryPrices) (off : Bool) (w : Window) :=
  sumTo (fun l => sumTo (fun e =>
    rowWeight q 16 w (e+(q+1)*l) * B w.k e l off)
    (entrySpan q w-l)) (entrySpan q w)

/-- Six seed comparisons per k, using the readCount layout emitted by
    generators/entry_panel.py. -/
def SeedSlice (q : ℕ) (B : EntryPrices) (word : ℕ) (k : Fin (q-1)) : Prop :=
  ∀ y : Fin 3, ∀ off : Bool,
    pricedTotal q B off
      ⟨k.val,0,y.val,q-k.val-y.val,0,if y.val=0 then 0 else 2,
        if q-k.val-y.val=0 then 0 else 2⟩ ≤ readCount word off k.val

theorem panelTotal_le_pricedTotal {q : ℕ} {Z : WideFinal.SmallLane.Panel} {B : EntryPrices}
    (prices : ∀ k, PriceSlice q Z B k) (off : Bool) (w : Window) :
    panelTotal q Z off w ≤ pricedTotal q B off w := by
  simp only [panelTotal,pricedTotal,sumTo_eq]
  refine sum_le_sum fun l _ => sum_le_sum fun e he => Nat.mul_le_mul_left _ ?_
  have h := mem_range.mp he
  unfold entrySpan at h
  have two := le_max_left 2 w.x
  have hk : w.k < q-1 := by omega
  have hl' : l < q-1-w.k := by omega
  have he' : e < q-1-w.k-l := by omega
  exact prices ⟨w.k,hk⟩ ⟨l,hl'⟩ ⟨e,he'⟩ off

theorem readyEndAt_of_table {q word : ℕ} {Z : WideFinal.SmallLane.Panel} {B : EntryPrices}
    (dom : ∀ w : Window, tagged q w → w.tx = 0 →
      ∀ r, incomingWord 16 7 q w r ≤ incomingWord 16 7 q (reduce q w) r)
    (prices : ∀ k, PriceSlice q Z B k) (seeds : ∀ k, SeedSlice q B word k) :
    ∀ i : Fin 3, ReadyEndAt i q Z (readCount word) := by
  refine readyEndAt_of_reduced dom ?_
  intro k hk y hy off
  exact (panelTotal_le_pricedTotal prices off _).trans
    (seeds ⟨k,by omega⟩ ⟨y,by omega⟩ off)

#print axioms readyEndAt_of_table
end TaggedOK
end Six
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
