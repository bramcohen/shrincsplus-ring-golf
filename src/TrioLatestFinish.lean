import TrioJointFinish
import TrioLatestRate
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
open Cert (exactMean)

namespace Window.Latest
open Trio.Joint (wire Wire encode offset)
variable {q : ℕ} (D : Finset (Fin q))
def markCost (q : ℕ) : ℚ :=
  496 * q.choose 4 * 2049^3 / 2048^12 * squareCeiling q
def momentGoal (i : Fin 31) :=
  umean (Helpers i) (fun B => umean (Matrix (load i)) (jointMass i B)) ≤ markCost (load i)
theorem localized (hD : D.card=4) (f : (Fin q → Path) → ℚ)
    (hf : ∀ B, marked D B → umean (Fin q → Path) (fun Y => f (mix D B Y)) ≤ squareCeiling q) :
    umean (Fin q → Path) (fun B => if marked D B then f B else 0) ≤
      496*2049^3/2048^12*squareCeiling q := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (rate D hD) (Nat.cast_nonneg _))
  rw [freshAverage D,←umean_mul_right]
  apply umean_mono
  intro B
  by_cases h : marked D B
  · simpa only [mixed,h,if_true,one_mul] using hf B h
  simp only [mixed,h,if_false,umean_const,zero_mul,le_refl]

variable (i : Fin 31)
theorem estimateFresh (h : freshGoal i) : momentGoal i := by
  let T : Finset (Finset (Fin (load i))) := univ.powersetCard 4
  let f (B : Helpers i) := umean (Matrix (load i)) (productSquare i B)
  let g (D) (B : Helpers i) := if marked D B then f B else 0
  have nn (B : Helpers i) (D) (_ : D ∈ T) : 0 ≤ g D B := by
    unfold g
    split
    · exact umean_nonneg fun _ => sq_nonneg _
    exact le_rfl
  have each (B : Helpers i) : umean (Matrix (load i)) (jointMass i B) ≤ ∑ D ∈ T, g D B := by
    change umean (Matrix (load i)) (fun R => jointMass i B R) ≤ _
    by_cases hp : relay 4 0 B
    · obtain ⟨k,hk,j,hj⟩ := hp
      obtain ⟨S,hs,he⟩ := exists_subset_card_eq hj
      have mem : S ∈ T := mem_powersetCard.mpr ⟨subset_univ _,he⟩
      apply le_trans _ (single_le_sum (nn B) mem)
      have hm : marked S B := ⟨⟨k,hk.1⟩,j,hs⟩
      unfold g
      rw [if_pos hm]
      have hp : relay 4 0 B := ⟨k,hk,j,hj⟩
      apply umean_mono
      intro R
      simp only [jointMass,if_pos hp,productSquare,le_refl]
    simp only [jointMass,if_neg hp,umean_const]
    exact sum_nonneg (nn B)
  unfold momentGoal
  apply (umean_mono each).trans
  rw [umean_sum]
  apply (sum_le_sum fun D hD => localized D (mem_powersetCard.mp hD).2 f
    (h D (mem_powersetCard.mp hD).2)).trans
  rw [sum_const,nsmul_eq_mul,show T.card=(load i).choose 4 by simp [T],markCost]
  exact le_of_eq (by ring)
theorem estimatePrefix (hi : layer i=0) (hq : load i=16 ∨ load i=17 ∨ load i=18)
    (h : prefixGoal i) : momentGoal i := by
  apply estimateFresh
  intro E hE P hp
  have swap (f : Helpers i → Matrix (load i) → ℚ) :
      umean (Helpers i) (fun Y => umean _ (f Y)) =
        umean (Matrix (load i)) (fun S => umean _ (fun Y => f Y S)) := by
    unfold umean
    rw [←sum_div,←sum_div,sum_comm,div_div,div_div,mul_comm]
  rw [swap (fun Y => productSquare i (mix E P Y))]
  apply le_trans _ (umean_const (Matrix (load i)) _).le
  exact umean_mono fun S => integrateTail i E P S hi hq hE (h E hE P hp S)
theorem estimateEarly (hi : layer i=0) (hq : load i=16 ∨ load i=17 ∨ load i=18)
    (h : earlyGoal i) : momentGoal i := by
  apply estimatePrefix i hi hq
  intro E hE P hp S
  exact integrateBridge i E P S hi hE (h E hE P hp S)
theorem momentClosed (hi : layer i=0) (hq : load i=16 ∨ load i=17 ∨ load i=18) :
    momentGoal i := estimateEarly i hi hq (Early.earlyClosed i hi hq)
def markFee := Cells.weight Windows.G i * (markCost (load i) * d .equal)
theorem jointAllowance (h : momentGoal i) :
    amount i (fullEarlier lawTrim i) ≤ amount i (fourthEarlier i) + markFee i := by
  unfold amount markFee
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ (Cells.nonneg _ _)
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_right h (repricing .equal).1.le))
  rw [←umean_mul_right,←umean_add]
  apply umean_mono
  intro B
  rw [←umean_mul_right,←umean_add]
  apply umean_mono
  intro R
  by_cases hp : relay 4 0 B
  · simpa only [fourthEarlier,jointMass,if_pos hp,zero_add] using jointCap i B R
  simp only [fourthEarlier,jointMass,if_neg hp,zero_mul,add_zero,le_refl]
theorem jointSum : markFee 6 + markFee 7 + markFee 8 ≤ 352614/10^9 := by decide +kernel
theorem chargeJoint (h6 : momentGoal 6) (h7 : momentGoal 7) (h8 : momentGoal 8) :
    amount 6 (fullEarlier lawTrim 6) + amount 7 (fullEarlier lawTrim 7) + amount 8 (fullEarlier lawTrim 8) ≤
    amount 6 (fourthEarlier 6) + amount 7 (fourthEarlier 7) + amount 8 (fourthEarlier 8) + 352614/10^9 := by
  linarith only [jointAllowance 6 h6,jointAllowance 7 h7,jointAllowance 8 h8,jointSum]
theorem chargeLatest :
    amount 6 (fullEarlier lawTrim 6) + amount 7 (fullEarlier lawTrim 7) + amount 8 (fullEarlier lawTrim 8) ≤
    amount 6 (fourthEarlier 6) + amount 7 (fourthEarlier 7) + amount 8 (fourthEarlier 8) + 352614/10^9 :=
  chargeJoint (momentClosed 6 (by decide) (by decide)) (momentClosed 7 (by decide) (by decide))
    (momentClosed 8 (by decide) (by decide))
#print axioms chargeLatest
end Window.Latest
end
end Short2755.Primary.TrioCross
