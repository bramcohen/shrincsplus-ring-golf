import Uniform2754FinalSeven
import Uniform2754OrdinaryHistoryTimedWhole
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset RapidRank _root_.Alias29.PairLite
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000


open Partial.Flex.Wide.History2754.Witness Partial.Flex.Wide.History2754.Witness.Discount
open scoped Classical
variable {u q k s blast burst cut : ℕ} {B : Pricing} {d : Fin 4} {C : RowCost (Fin q)}


theorem Seven.integer (t : Fin 3) {a : ℕ}
    (h : Seven (Event.width t) q k (2^192) blast burst cut d C B)
    (p : firstSum (Event.width t) q false (B 0 false) ≤ a * (Event.width t)^q) :
    rawKept (Event.width t) k d C ≤ a/(2:ℚ)^192 := by
  refine (h.scalar (widthOK t) (by positivity) false).trans ?_
  have y : 0 < Event.width t := by
    have z := widthOK t
    rcases z with z|z|z <;> omega
  have e : starting (Event.width t) q false (bill (2^192) (B 0 false)) =
      (firstSum (Event.width t) q false (B 0 false):ℚ) / (Event.width t:ℚ)^q / (2:ℚ)^192 := by
    simp only [starting,firstSum,bill,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,sum_div]
    apply sum_congr rfl
    intro l _
    ring
  rw [e]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast p


end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
open Contacts Batch Finset Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
abbrev Amounts := Fin 3 → Fin 28 → Fin 4 → ℕ
def retainedPrice (a : Amounts) : Rates := fun k i =>
  if i.val+1 ≤ 2 then 0 else
  ∑ j : Fin 44, if h : covers j then
    Load.unitCap k * (a k i ⟨j.val-28,by unfold covers at h;omega⟩ / (2:ℚ)^192)
    else 0

def Checks (guide : Guide) (a : Amounts) :=
  ∀ (k : Fin 3) (i : Fin 28), 2 < i.val+1 → ∀ d : Fin 4,
    ∃ blast burst cut B, Seven (Event.width k) (i.val+1) 26 (2^192) blast burst cut d
        (timedComputed guide k (i.val+1) d) B ∧
      Paired.firstSum (Event.width k) (i.val+1) false (B 0 false) ≤
        a k i d * (Event.width k)^(i.val+1)

theorem Checks.charge {guide : Guide} {a : Amounts} (h : Checks guide a) :
    tableCost (keptLayers (timedComputed guide) 26) ≤ tableCost (retainedPrice a) := by
  apply tableMono
  intro k i
  unfold keptLayers retainedPrice
  dsimp only
  split
  · exact le_rfl
  next high =>
    apply sum_le_sum
    intro j _
    split
    · obtain ⟨_,_,_,_,cert,price⟩ := h k i (by omega) ⟨j.val-28,by unfold covers at *;omega⟩
      exact mul_le_mul_of_nonneg_left (Seven.integer k cert price) (Load.capPos _)
    exact le_rfl
#print axioms Checks.charge
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
