import FinitePrices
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
open Shared RootIndividual
set_option maxHeartbeats 8000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 5000
variable (i : Fin 31)
open Window
def wideSquareCeiling : ℕ → ℕ
  | 16 => 100227353122
  | 17 => 147666700573
  | 18 => 215038305013
  | _ => 0
def wideJointCount (q : ℕ) : ℚ :=
  680 * q.choose 4 * 2049^3 / 2048^12 * wideSquareCeiling q
def wideJointEstimate := umean (Helpers i) (fun B => umean (Matrix (load i)) (jointMass i B)) ≤ wideJointCount (load i)
def wideJointFee := Cells.weight Windows.G i * (wideJointCount (load i) * d .equal)
theorem wideJointAllowance (h : wideJointEstimate i) :
    amount i (fullEarlier lawTrim i) ≤ amount i (fourthEarlier i) + wideJointFee i := by
  unfold amount wideJointFee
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
theorem wideJointSum : wideJointFee 6 + wideJointFee 7 + wideJointFee 8 ≤ 626981/10^9 := by decide +kernel
theorem wideChargeJoint (h6 : wideJointEstimate 6) (h7 : wideJointEstimate 7) (h8 : wideJointEstimate 8) :
    amount 6 (fullEarlier lawTrim 6) + amount 7 (fullEarlier lawTrim 7) + amount 8 (fullEarlier lawTrim 8) ≤
    amount 6 (fourthEarlier 6) + amount 7 (fourthEarlier 7) + amount 8 (fourthEarlier 8) + 626981/10^9 := by
  linarith only [wideJointAllowance 6 h6,wideJointAllowance 7 h7,wideJointAllowance 8 h8,wideJointSum]

theorem wideLocalized {q : ℕ} (D : Finset (Fin q)) (hD : D.card=4) (f : (Fin q → Rank.Path) → ℚ)
    (hf : ∀ B, marked D B → umean (Fin q → Rank.Path) (fun Y => f (mix D B Y)) ≤ wideSquareCeiling q) :
    umean (Fin q → Rank.Path) (fun B => if marked D B then f B else 0) ≤
      680*2049^3/2048^12*wideSquareCeiling q := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (markRate D hD) (Nat.cast_nonneg _))
  rw [freshAverage D,←umean_mul_right]
  apply umean_mono
  intro B
  by_cases h : marked D B
  · simpa only [Window.mixed,h,if_true,one_mul] using hf B h
  simp only [Window.mixed,h,if_false,umean_const,zero_mul,le_refl]

def wideFreshGoal := ∀ D : Finset (Fin (load i)), D.card=4 → ∀ B, marked D B →
  umean (Helpers i) (fun Y => umean (Matrix (load i)) (productSquare i (mix D B Y))) ≤ wideSquareCeiling (load i)
theorem wideEstimateFresh (h : wideFreshGoal i) : wideJointEstimate i := by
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
  unfold wideJointEstimate
  apply (umean_mono each).trans
  rw [umean_sum]
  apply (sum_le_sum fun D hD => wideLocalized D (mem_powersetCard.mp hD).2 f
    (h D (mem_powersetCard.mp hD).2)).trans
  rw [sum_const,nsmul_eq_mul,show T.card=(load i).choose 4 by simp [T],wideJointCount]
  exact le_of_eq (by ring)

variable (D : Finset (Fin (load i))) (B : Helpers i) (R : Matrix (load i))
def wideCapA : ℕ → ℚ
  | 16 => 76506
  | 17 => 89496
  | 18 => 104189
  | _ => 0
theorem wideAllowed (q : ℕ) (hq : q=16 ∨ q=17 ∨ q=18) :
    0 ≤ capC q ∧ bound ((q-4:ℕ):ℚ) ≤ capC q ∧
    wideCapA q * capB q * capC q ≤ wideSquareCeiling q := by
  rcases hq with rfl|rfl|rfl <;> decide +kernel

def widePrefixGoal := ∀ E : Finset (Fin (load i)), E.card=4 → ∀ P, marked E P → ∀ S,
    umean (Helpers i) (fun Y => ((before i E P S Y):ℚ)^2) ≤ wideCapA (load i) * capB (load i)
theorem wideIntegrateTail (hi : layer i=0) (hq : load i=16 ∨ load i=17 ∨ load i=18)
    (hD : D.card=4) (hf : umean (Helpers i) (fun Y => ((before i D B R Y):ℚ)^2) ≤
      wideCapA (load i) * capB (load i)) :
    umean (Helpers i) (fun Y => productSquare i (mix D B Y) R) ≤ wideSquareCeiling (load i) := by
  apply le_trans _ (wideAllowed _ hq).2.2
  apply le_trans _ (mul_le_mul_of_nonneg_right hf (wideAllowed _ hq).1)
  rw [averageSwitch D,←umean_mul_right]
  apply umean_mono
  intro Y
  apply le_trans _ (mul_le_mul_of_nonneg_left (boundTail i D B R hi hq hD Y) (sq_nonneg _))
  rw [←umean_mul_left]
  apply umean_mono
  intro x
  have top : prefixAB i D B R (switch D Y x) ≤ before i D B R Y :=
    le_sup (f:=fun z => prefixAB i D B R (switch D Y z)) (mem_univ x)
  unfold productSquare
  rw [Nat.cast_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr top) 2) (sq_nonneg _)

theorem wideEstimatePrefix (hi : layer i=0) (hq : load i=16 ∨ load i=17 ∨ load i=18)
    (h : widePrefixGoal i) : wideJointEstimate i := by
  apply wideEstimateFresh
  intro E hE P hp
  have swap (f : Helpers i → Matrix (load i) → ℚ) :
      umean (Helpers i) (fun Y => umean _ (f Y)) =
        umean (Matrix (load i)) (fun S => umean _ (fun Y => f Y S)) := by
    unfold umean
    rw [←sum_div,←sum_div,sum_comm,div_div,div_div,mul_comm]
  rw [swap (fun Y => productSquare i (mix E P Y))]
  apply le_trans _ (umean_const (Matrix (load i)) _).le
  exact umean_mono fun S => wideIntegrateTail i E P S hi hq hE (h E hE P hp S)
def wideEarlyGoal := ∀ E : Finset (Fin (load i)), E.card=4 → ∀ P, marked E P → ∀ S,
    umean (Helpers i) (fun Y => ((earlyMax i E P S Y):ℚ)^2) ≤ wideCapA (load i)
theorem wideIntegrateBridge (hi : layer i=0) (hD : D.card=4)
    (h : umean (Helpers i) (fun Y => ((earlyMax i D B R Y):ℚ)^2) ≤ wideCapA (load i)) :
    umean (Helpers i) (fun Y => ((before i D B R Y):ℚ)^2) ≤ wideCapA (load i) * capB (load i) := by
  have nn : 0 ≤ capB (load i) := by
    have card : 1 ≤ load i := by
      have p := card_le_univ D
      rw [Fintype.card_fin,hD] at p
      omega
    have nn : 0 ≤ (load i-1:ℚ) := sub_nonneg.mpr (by exact_mod_cast card)
    unfold capB
    dsimp
    positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right h nn)
  rw [Middle.averageSwitch D,←umean_mul_right]
  apply umean_mono
  intro Y
  apply le_trans _ (mul_le_mul_of_nonneg_left
      (Middle.secondBridge D (middleOrigin i D B Y) hD) (sq_nonneg _))
  rw [←umean_mul_left]
  apply umean_mono
  intro x
  rw [←mul_pow,←Nat.cast_mul]
  exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (beforeBound i D B R hi Y x)) 2
theorem wideEstimateEarly (hi : layer i=0) (hq : load i=16 ∨ load i=17 ∨ load i=18)
    (h : wideEarlyGoal i) : wideJointEstimate i := by
  apply wideEstimatePrefix i hi hq
  intro E hE P hp S
  exact wideIntegrateBridge i E P S hi hE (h E hE P hp S)
theorem wideChargeEarly (h6 : wideEarlyGoal 6) (h7 : wideEarlyGoal 7) (h8 : wideEarlyGoal 8) :
    amount 6 (fullEarlier lawTrim 6) + amount 7 (fullEarlier lawTrim 7) + amount 8 (fullEarlier lawTrim 8) ≤
    amount 6 (fourthEarlier 6) + amount 7 (fourthEarlier 7) + amount 8 (fourthEarlier 8) + 626981/10^9 :=
  wideChargeJoint (wideEstimateEarly 6 (by decide) (by decide) h6)
    (wideEstimateEarly 7 (by decide) (by decide) h7) (wideEstimateEarly 8 (by decide) (by decide) h8)
#print axioms wideChargeEarly
end
end Short2755.Primary.TrioCross
