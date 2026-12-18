import Uniform2754SmallDueGroup
import Uniform2754SmallDueAudit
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

abbrev Price8 (n : ℕ) := Mask → Trace8 (Fin n)

def dutyReceipt (choose : Guide) (i : Fin 3) (d : Fin 4) (m : Mask)
    (g : Fin n → Status) (r : Fin n → Choice) (V : Price8 n) :=
  let t := afterwards 7 g defer r
  ∀ z ∈ Wide.available (Event.width i) 8 t, Bands.activations t z < 26 →
    0 < (∏ j,Wide.fee (Event.width i) 8 (t j) (z j)) →
    Bands.Cohorts.Tariffs (Event.width i) n d m g r z (choose i n d m g r z)
      (fun v => V v (entered t z) (live (moved 8 t z)).card)

def total8 (g : Fin n → Status) (u : ℕ) (V : Price8 n) :=
  ∑ v : Mask,groupPrice g u 26 v (V v)

theorem receiptBound {V : Price8 n} (lim : n ≤ 28)
    (dom : Paired.History2754Arrival.domain 8 (afterwards 7 g defer r))
    (nn : ∀ v S j,0 ≤ V v S j) (pay : dutyReceipt choose i d m g r V) :
    lastKept (Event.width i) 26 (netComputed choose i n d) m g r ≤
      total8 (afterwards 7 g defer r) (Event.width i) V := by
  let t := afterwards 7 g defer r
  let u := Event.width i
  refine le_trans (b:=∑ v : Mask,groupMass t u 26 v (V v)) ?_
    (sum_le_sum fun v _ => groupBound dom v u 26 (V v) (nn v))
  unfold lastKept plainKeep groupMass
  conv_rhs => rw [sum_comm]
  apply sum_le_sum
  intro z hz
  have pos : 0 ≤ (∏ j,Wide.fee u 8 (t j) (z j)) :=
    prod_nonneg fun _ _ => Paired.costPos ..
  simp only [finalMass,show (8:Fin 11).val = 8 by rfl,mul_assoc,←mul_sum]
  by_cases low : Bands.activations t z < 26
  · have old : Paired.History2754Arrival.count t (Choice.plain ∘ z) < 26 := low
    simp only [t,u] at pos old low ⊢
    rw [if_pos old]
    simp only [if_pos low]
    rcases pos.eq_or_lt with zero|yes
    · rw [←zero,zero_mul,zero_mul]
    apply mul_le_mul_of_nonneg_left _ yes.le
    refine (min_le_left ..).trans ?_
    have row := tariffRow (pay z hz low yes)
    simp only [max_eq_right (nn _ _ _)] at row
    exact row
  have old : ¬ Paired.History2754Arrival.count t (Choice.plain ∘ z) < 26 := low
  simp only [t,u] at old low ⊢
  simp only [if_neg low,if_neg old,mul_zero,sum_const_zero,le_refl]
#print axioms receiptBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
