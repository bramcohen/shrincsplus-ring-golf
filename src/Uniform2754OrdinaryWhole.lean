import Uniform2754OrdinaryReplayAll
import Uniform2754Ordinary
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
open Contacts Batch Finset Partial.Flex.Wide.History2754.Witness
open Partial.Flex.Wide.History2754.Witness.Discount
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000

abbrev Costs := ∀ (_ : Fin 3) (n : ℕ),Fin 4 → RowCost (Fin n)

def covers (j : Fin 44) := 28 ≤ j.val ∧ j.val ≤ 31
def otherLayers : Rates := fun k i => if i.val+1 ≤ 2 then 0 else
  ∑ j : Fin 44, if covers j then 0 else occurrenceCost (deepAt j.val) k (i.val+1)

def fourLayers (C : Costs) : Rates := fun k i =>
  let n := i.val+1
  if n ≤ 2 then 0 else
  ∑ j : Fin 44, if h : covers j then
    let d : Fin 4 := ⟨j.val-28,by unfold covers at h;omega⟩
    Load.unitCap k * maskedRaw (Event.width k) d (costRows (Event.width k) (C k n d))
    else 0

def priced (C : Costs) := ∀ k n,3 ≤ n → n ≤ 28 → ∀ d,
  (∀ m g r b,0 ≤ C k n d m g r b) ∧ PriceChecks k n d (C k n d)

/-- The new four-layer sum replaces all earlier charges in its range.
    In particular layer 32 is not counted again in the boundary bill. -/
theorem wholeBill (C : Costs) (p : priced C) :
    smallBill deepRate ≤ tableCost (fourLayers C) + tableCost otherLayers := by
  rw [←tablePlus]
  apply tableMono
  intro k i
  unfold fourLayers otherLayers
  dsimp only
  by_cases low : i.val+1 ≤ 2
  · simp only [if_pos low,tiny k _ low,add_zero,le_refl]
  rw [if_neg low,if_neg low,←sum_add_distrib]
  unfold deepRate
  apply sum_le_sum
  intro j _
  by_cases h : covers j
  · rw [dif_pos h,if_pos h,add_zero]
    let d : Fin 4 := ⟨j.val-28,by unfold covers at h;omega⟩
    have e : j.val = 28+d.val := by dsimp [d]; unfold covers at h;omega
    have lo : 3 ≤ i.val+1 := by omega
    have hi : i.val+1 ≤ 28 := by omega
    obtain ⟨nn,check⟩ := p k _ lo hi d
    exact (show occurrenceCost (deepAt j.val) k (i.val+1) =
      occurrenceCost (deepAt (28+d.val)) k (i.val+1) by rw [e]).le.trans
        (replayAll k _ d _ lo hi nn check)
  rw [dif_neg h,if_neg h,zero_add]

theorem pooled (C : Costs) (p : priced C) {x y : ℚ}
    (new : tableCost (fourLayers C) ≤ x/10^6)
    (rest : tableCost otherLayers ≤ y/10^6) :
    smallBill deepRate ≤ (x+y)/10^6 := by
  rw [add_div]
  exact (wholeBill C p).trans (add_le_add new rest)
#print axioms pooled
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
