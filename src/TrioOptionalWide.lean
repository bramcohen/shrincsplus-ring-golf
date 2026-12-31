import FaceWide
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 9000
open Cert (exactMean)

namespace Window.Latest
open Trio.Joint (wire Wire encode offset)
variable {q : ℕ} (D : Finset (Fin q))
def markCostWide (q : ℕ) : ℚ :=
  496 * q.choose 4 * 2049^3 / 2048^12 * squareCeilingWide q
def momentGoalWide (i : Fin 31) :=
  umean (Helpers i) (fun B => umean (Matrix (load i)) (jointMass i B)) ≤ markCostWide (load i)
theorem localizedWide (hD : D.card=4) (f : (Fin q → Path) → ℚ)
    (hf : ∀ B, marked D B → umean (Fin q → Path) (fun Y => f (mix D B Y)) ≤ squareCeilingWide q) :
    umean (Fin q → Path) (fun B => if marked D B then f B else 0) ≤
      496*2049^3/2048^12*squareCeilingWide q := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (rate D hD) (Nat.cast_nonneg _))
  rw [freshAverage D,←umean_mul_right]
  apply umean_mono
  intro B
  by_cases h : marked D B
  · simpa only [mixed,h,if_true,one_mul] using hf B h
  simp only [mixed,h,if_false,umean_const,zero_mul,le_refl]

#print axioms localizedWide
variable (i : Fin 31)
theorem estimateFreshWide (h : freshGoalWide i) : momentGoalWide i := by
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
  unfold momentGoalWide
  apply (umean_mono each).trans
  rw [umean_sum]
  apply (sum_le_sum fun D hD => localizedWide D (mem_powersetCard.mp hD).2 f
    (h D (mem_powersetCard.mp hD).2)).trans
  rw [sum_const,nsmul_eq_mul,show T.card=(load i).choose 4 by simp [T],markCostWide]
  exact le_of_eq (by ring)
#print axioms estimateFreshWide
theorem estimatePrefixWide (hi : layer i=0) (hq : WideLoad (load i))
    (h : prefixGoalWide i) : momentGoalWide i := by
  apply estimateFreshWide
  intro E hE P hp
  have swap (f : Helpers i → Matrix (load i) → ℚ) :
      umean (Helpers i) (fun Y => umean _ (f Y)) =
        umean (Matrix (load i)) (fun S => umean _ (fun Y => f Y S)) := by
    unfold umean
    rw [←sum_div,←sum_div,sum_comm,div_div,div_div,mul_comm]
  rw [swap (fun Y => productSquare i (mix E P Y))]
  apply le_trans _ (umean_const (Matrix (load i)) _).le
  exact umean_mono fun S => integrateTailWide i E P S hi hq hE (h E hE P hp S)
#print axioms estimatePrefixWide
theorem estimateEarlyWide (hi : layer i=0) (hq : WideLoad (load i))
    (h : earlyGoalWide i) : momentGoalWide i := by
  apply estimatePrefixWide i hi hq
  intro E hE P hp S
  exact integrateBridgeWide i E P S hi hE (h E hE P hp S)
#print axioms estimateEarlyWide
theorem momentClosedWide (hi : layer i=0) (hq : WideLoad (load i)) :
    momentGoalWide i := estimateEarlyWide i hi hq (Early.earlyClosedWide i hi hq)
#print axioms momentClosedWide
def markFeeWide := Cells.weight Windows.G i * (markCostWide (load i) * d .equal)
theorem jointAllowanceWide (h : momentGoalWide i) :
    amount i (fullEarlier lawTrim i) ≤ amount i (fourthEarlier i) + markFeeWide i := by
  unfold amount markFeeWide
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
#print axioms jointAllowanceWide
theorem chargeRowWide (hi : layer i=0) (hq : WideLoad (load i)) :
    amount i (fullEarlier lawTrim i) ≤ amount i (fourthEarlier i) + markFeeWide i :=
  jointAllowanceWide i (momentClosedWide i hi hq)
theorem price10 :
    amount 0 (fullEarlier lawTrim 0) ≤ amount 0 (fourthEarlier 0) + 6550695/10^12 :=
  (chargeRowWide 0 (by decide) (by decide)).trans (add_le_add le_rfl (by decide +kernel))
#print axioms price10
theorem price11 :
    amount 1 (fullEarlier lawTrim 1) ≤ amount 1 (fourthEarlier 1) + 14528314/10^12 :=
  (chargeRowWide 1 (by decide) (by decide)).trans (add_le_add le_rfl (by decide +kernel))
#print axioms price11
theorem price12 :
    amount 2 (fullEarlier lawTrim 2) ≤ amount 2 (fourthEarlier 2) + 27613732/10^12 :=
  (chargeRowWide 2 (by decide) (by decide)).trans (add_le_add le_rfl (by decide +kernel))
#print axioms price12
theorem price13 :
    amount 3 (fullEarlier lawTrim 3) ≤ amount 3 (fourthEarlier 3) + 45937353/10^12 :=
  (chargeRowWide 3 (by decide) (by decide)).trans (add_le_add le_rfl (by decide +kernel))
#print axioms price13
theorem price14 :
    amount 4 (fullEarlier lawTrim 4) ≤ amount 4 (fourthEarlier 4) + 67754074/10^12 :=
  (chargeRowWide 4 (by decide) (by decide)).trans (add_le_add le_rfl (by decide +kernel))
#print axioms price14
theorem price15 :
    amount 5 (fullEarlier lawTrim 5) ≤ amount 5 (fourthEarlier 5) + 89555879/10^12 :=
  (chargeRowWide 5 (by decide) (by decide)).trans (add_le_add le_rfl (by decide +kernel))
#print axioms price15
theorem price16 :
    amount 6 (fullEarlier lawTrim 6) ≤ amount 6 (fourthEarlier 6) + 107254745/10^12 :=
  (chargeRowWide 6 (by decide) (by decide)).trans (add_le_add le_rfl (by decide +kernel))
#print axioms price16
theorem price17 :
    amount 7 (fullEarlier lawTrim 7) ≤ amount 7 (fourthEarlier 7) + 117111639/10^12 :=
  (chargeRowWide 7 (by decide) (by decide)).trans (add_le_add le_rfl (by decide +kernel))
#print axioms price17
theorem price18 :
    amount 8 (fullEarlier lawTrim 8) ≤ amount 8 (fourthEarlier 8) + 117455250/10^12 :=
  (chargeRowWide 8 (by decide) (by decide)).trans (add_le_add le_rfl (by decide +kernel))
#print axioms price18
theorem price19 :
    amount 9 (fullEarlier lawTrim 9) ≤ amount 9 (fourthEarlier 9) + 108897696/10^12 :=
  (chargeRowWide 9 (by decide) (by decide)).trans (add_le_add le_rfl (by decide +kernel))
#print axioms price19
theorem price20 :
    amount 10 (fullEarlier lawTrim 10) ≤ amount 10 (fourthEarlier 10) + 93753440/10^12 :=
  (chargeRowWide 10 (by decide) (by decide)).trans (add_le_add le_rfl (by decide +kernel))
#print axioms price20
theorem price21 :
    amount 11 (fullEarlier lawTrim 11) ≤ amount 11 (fourthEarlier 11) + 75211562/10^12 :=
  (chargeRowWide 11 (by decide) (by decide)).trans (add_le_add le_rfl (by decide +kernel))
#print axioms price21
theorem price22 :
    amount 12 (fullEarlier lawTrim 12) ≤ amount 12 (fourthEarlier 12) + 56623813/10^12 :=
  (chargeRowWide 12 (by decide) (by decide)).trans (add_le_add le_rfl (by decide +kernel))

#print axioms chargeRowWide
#print axioms price22
theorem fee10 :
    amount 0 (fullEarlier lawTrim 0) ≤ amount 0 (fourthEarlier 0) + 6479604/10^12 :=
  (chargeRowFace 0 (by decide) (by decide)).trans (add_le_add le_rfl (by decide +kernel))
#print axioms fee10
theorem fee11 :
    amount 1 (fullEarlier lawTrim 1) ≤ amount 1 (fourthEarlier 1) + 14370647/10^12 :=
  (chargeRowFace 1 (by decide) (by decide)).trans (add_le_add le_rfl (by decide +kernel))
#print axioms fee11
theorem fee12 :
    amount 2 (fullEarlier lawTrim 2) ≤ amount 2 (fourthEarlier 2) + 27314055/10^12 :=
  (chargeRowFace 2 (by decide) (by decide)).trans (add_le_add le_rfl (by decide +kernel))
#print axioms fee12
theorem fee13 :
    amount 3 (fullEarlier lawTrim 3) ≤ amount 3 (fourthEarlier 3) + 45438821/10^12 :=
  (chargeRowFace 3 (by decide) (by decide)).trans (add_le_add le_rfl (by decide +kernel))
#print axioms fee13
theorem fee14 :
    amount 4 (fullEarlier lawTrim 4) ≤ amount 4 (fourthEarlier 4) + 67018777/10^12 :=
  (chargeRowFace 4 (by decide) (by decide)).trans (add_le_add le_rfl (by decide +kernel))
#print axioms fee14
theorem fee15 :
    amount 5 (fullEarlier lawTrim 5) ≤ amount 5 (fourthEarlier 5) + 88583979/10^12 :=
  (chargeRowFace 5 (by decide) (by decide)).trans (add_le_add le_rfl (by decide +kernel))
#print axioms fee15
theorem fee16 :
    amount 6 (fullEarlier lawTrim 6) ≤ amount 6 (fourthEarlier 6) + 106090768/10^12 :=
  (chargeRowFace 6 (by decide) (by decide)).trans (add_le_add le_rfl (by decide +kernel))
#print axioms fee16
theorem fee17 :
    amount 7 (fullEarlier lawTrim 7) ≤ amount 7 (fourthEarlier 7) + 115840691/10^12 :=
  (chargeRowFace 7 (by decide) (by decide)).trans (add_le_add le_rfl (by decide +kernel))
#print axioms fee17
theorem fee18 :
    amount 8 (fullEarlier lawTrim 8) ≤ amount 8 (fourthEarlier 8) + 116180573/10^12 :=
  (chargeRowFace 8 (by decide) (by decide)).trans (add_le_add le_rfl (by decide +kernel))
#print axioms fee18
theorem fee19 :
    amount 9 (fullEarlier lawTrim 9) ≤ amount 9 (fourthEarlier 9) + 107715889/10^12 :=
  (chargeRowFace 9 (by decide) (by decide)).trans (add_le_add le_rfl (by decide +kernel))
#print axioms fee19
theorem fee20 :
    amount 10 (fullEarlier lawTrim 10) ≤ amount 10 (fourthEarlier 10) + 92735986/10^12 :=
  (chargeRowFace 10 (by decide) (by decide)).trans (add_le_add le_rfl (by decide +kernel))
#print axioms fee20
theorem fee21 :
    amount 11 (fullEarlier lawTrim 11) ≤ amount 11 (fourthEarlier 11) + 74395333/10^12 :=
  (chargeRowFace 11 (by decide) (by decide)).trans (add_le_add le_rfl (by decide +kernel))
#print axioms fee21
theorem fee22 :
    amount 12 (fullEarlier lawTrim 12) ≤ amount 12 (fourthEarlier 12) + 56009306/10^12 :=
  (chargeRowFace 12 (by decide) (by decide)).trans (add_le_add le_rfl (by decide +kernel))
#print axioms fee22
end Window.Latest
end
end Short2755.Primary.TrioCross
