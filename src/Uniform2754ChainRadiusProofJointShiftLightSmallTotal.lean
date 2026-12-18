import Uniform2754ChainRadiusProofJointShiftLightBlank
import Uniform2754ChainRadiusProofJointShiftLightSmallProof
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

namespace SmallOK

def scaled (t : Fin 28) (i : Fin 3) (W : Counter) (P : Marked → ℕ) (p : ℕ) :=
  Load.commonPrice i t * (4 * (Load.unitCap i * price (t.val+1) i W P p)) * 10^6

structure WidthBound (t : Fin 28) (i : Fin 3) (W : Counter) (P : Marked → ℕ)
    (v : Fin 8 → ℕ) : Prop where
  valid : SmallOK (t.val+1) i W P
  bound : ∀ p : Fin 8, scaled t i W P p.val ≤ (v p:ℚ)/10^9

theorem bill (t : Fin 28) (H : Thresholds) (eq : ∀ i, H i t = (1,1))
    (W : Fin 3 → Counter) (P : Fin 3 → Marked → ℕ) (v : Fin 3 → Fin 8 → ℕ)
    (ok : ∀ i, WidthBound t i (W i) (P i) (v i)) :
    (∑ p ∈ range 8, subtotal grid H t p) ≤ ∑ i, ∑ p, ((v i p:ℚ)/10^9) := by
  have ht := (ok 0).valid.low
  conv_rhs => rw [sum_comm]
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_le_sum fun p _ => ?_
  unfold subtotal
  rw [if_neg (by omega),sum_mul]
  refine sum_le_sum fun i _ => le_trans ?_ ((ok i).bound p)
  unfold scaled
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (by unfold Load.commonPrice Load.common;positivity)
  have four (a : ℚ) : 4*a = ∑ _ : Fin 4, a := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
  rw [four,eq]
  exact sum_le_sum fun d _ => mul_le_mul_of_nonneg_left
    ((ok i).valid.ticketLe d p) (Load.capPos i)

#print axioms bill
end SmallOK
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius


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
open PhysicalSum.ChainRim
namespace WideFinal
set_option maxHeartbeats 4500000
open Bands.Cohorts.ChainRim.Narrow.Carry (finalCeiling lastLayer)
open Bands.Cohorts.ChainRim.Adjusted.Tight
open PhysicalSum.ChainRim.PackedRow.MenuDP
set_option maxHeartbeats 7500000
set_option maxRecDepth 44000
open PhysicalSum.ChainRim.PackedRow.MenuDP.Shift
open Wide.History2754.Draws
open Wide.History2754.Draws

open Paired.Duty.Numeric
open Paired.RapidRank

theorem firstOrDue : ∀ d : Fin 4, ∀ i j : Bool, ∀ m ∈ Paired.Duty.selected d i j,
    Partial.due i d m=∅ → i=false ∧ j=false ∧ m ∈ Bands.first d := by decide +kernel

def dueSum (k e l s : ℕ) :=
  ∑ a : Fin 4, (fullCoeff 16 7 k (Paired.lanes e l) {a} true s +
    fullCoeff 16 7 k (Paired.lanes e l) {a} false s)

theorem dueEq (k e l s : ℕ) (hs : s ≤ k+e+l) :
    dueSum k e l s =
    ∑ m : Mask, ∑ a : Fin 4, basisWeight 16 k (Paired.lanes e l) {a} m s := by
  have ok : s < populationSize k (Paired.lanes e l)+1 := Nat.lt_succ_of_le hs
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [basisWeight,singleton_nonempty,if_true,one_mul,
    coveredFull _ _ _ _ _ _ _ ok,sum_add_distrib]

theorem allMaskBound (u k e l s q b X Y : ℕ) (I : Finset Mask) (L : Mask → Mask) (G : Mask → ℕ)
    (hq : k+e+l≤5) (hs : s≤k+e+l)
    (ne : ∀ m ∈ I,m.Nonempty)
    (hx : ∀ m ∈ I,L m=∅ → G m ≤ X)
    (hy : ∀ m ∈ I, (L m).card=1 → s+b+1≤q ∧ 2≤e+l → G m ≤ Y)
    (hz : ∀ m ∈ I, 2 ≤ (L m).card →
      weight 5 u k (Paired.lanes e l) q b (e+l) s (L m) m * G m = 0) :
    (∑ m ∈ I, weight 5 u k (Paired.lanes e l) q b (e+l) s (L m) m * G m) ≤
      livePrice k e l s * X + dueSum k e l s * Y := by
  rw [liveEq _ _ _ _ (by omega) hs,dueEq _ _ _ _ hs,sum_mul,sum_mul]
  let x := fun m : Mask => basisWeight 16 k (Paired.lanes e l) ∅ m s
  let y := fun m : Mask => ∑ a : Fin 4, basisWeight 16 k (Paired.lanes e l) {a} m s
  refine le_trans (b:=∑ m ∈ I, (x m*X+y m*Y)) (sum_le_sum fun m hm => ?_) ?_
  · by_cases many : 2 ≤ (L m).card
    · rw [hz m hm many];exact Nat.zero_le _
    unfold weight
    rw [if_pos (by omega)]
    unfold eligibleWeight
    dsimp only
    split
    · rename_i el
      by_cases one : (L m).card=1
      · have ue := hy m hm one (by omega)
        obtain ⟨a,ha⟩ := card_eq_one.mp one
        rw [ha]
        refine le_trans ?_ (Nat.le_add_left _ _)
        refine Nat.mul_le_mul ?_ ue
        change basisWeight 16 k (Paired.lanes e l) {a} m s ≤ y m
        exact single_le_sum (f:=fun t : Fin 4 => basisWeight 16 k (Paired.lanes e l) {t} m s)
          (fun _ _ => Nat.zero_le _) (mem_univ a)
      have h := card_eq_zero.mp (show (L m).card=0 by omega)
      rw [h]
      exact (Nat.mul_le_mul_left _ (hx m hm h)).trans (Nat.le_add_right _ _)
    rw [zero_mul]; exact Nat.zero_le _
  rw [sum_add_distrib]
  apply Nat.add_le_add
  · have sub : I ⊆ (univ : Finset Mask).erase ∅ := fun m hm =>
      mem_erase.mpr ⟨(ne m hm).ne_empty,mem_univ _⟩
    simp only [x,basisWeight,Finset.not_nonempty_empty,if_false]
    exact sum_le_sum_of_subset sub
  exact sum_le_sum_of_subset (subset_univ _)

#print axioms allMaskBound
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

