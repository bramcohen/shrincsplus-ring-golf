import TrioBridgeRate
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

namespace Window
open Trio.Joint (wire Wire encode offset)
open Middle (Digit)
variable (i : Fin 31) (D : Finset (Fin (load i))) (B : Helpers i) (R : Matrix (load i))
def earlyMax (Y : Helpers i) := univ.sup fun x => univ.sup fun y =>
    (earlyKeys i (mix D B (switch D (Middle.switch D Y x) y)) R).card
def earlyGoal := ∀ E : Finset (Fin (load i)), E.card=4 → ∀ P, marked E P → ∀ S,
    umean (Helpers i) (fun Y => ((earlyMax i E P S Y):ℚ)^2) ≤ capA (load i)
def middleOrigin (Y : Helpers i) (j : Fin (load i)) :=
  if j ∈ D then (wire (B j)).val/32768 else (wire (Y j)).val/67108864
theorem middleValue (Y : Helpers i) (x : Fin (load i) → Digit) (y : Fin (load i) → Suf) :
    (fun j => (wire (mix D B (switch D (Middle.switch D Y x) y) j)).val/32768) =
      Middle.state D (middleOrigin i D B Y) x := by
  funext j
  by_cases hj : j ∈ D
  · simp [mix,hj,Middle.state,middleOrigin]
  have h (v : Wire) (z : Suf) : (replace v z).val/32768=v.val/32768 := by
    have := z.isLt
    unfold replace
    simp only
    omega
  simp only [mix,hj,if_false,switch,Middle.switch,switchWire,Middle.switchWire,h,Middle.read,Middle.state,middleOrigin]
theorem beforeBound (hi : layer i=0) (Y : Helpers i) (x : Fin (load i) → Digit) :
    before i D B R (Middle.switch D Y x) ≤
      earlyMax i D B R Y * bridgeCount (Middle.state D (middleOrigin i D B Y) x) D := by
  unfold before
  apply Finset.sup_le
  intro y _
  unfold prefixAB
  apply Nat.mul_le_mul
  · let f (x : Fin (load i) → Digit) (y : Fin (load i) → Suf) :=
      (earlyKeys i (mix D B (switch D (Middle.switch D Y x) y)) R).card
    exact (le_sup (f:=f x) (mem_univ y)).trans (le_sup (f:=fun z => univ.sup (f z)) (mem_univ x))
  rw [←middleValue i D B Y x y]
  exact widthCap i D _ R hi
theorem integrateBridge (hi : layer i=0) (hD : D.card=4)
    (h : umean (Helpers i) (fun Y => ((earlyMax i D B R Y):ℚ)^2) ≤ capA (load i)) :
    umean (Helpers i) (fun Y => ((before i D B R Y):ℚ)^2) ≤ capA (load i) * capB (load i) := by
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
theorem estimateEarly (hi : layer i=0) (hq : load i=16 ∨ load i=17 ∨ load i=18)
    (h : earlyGoal i) : jointEstimate i := by
  apply estimatePrefix i hi hq
  intro E hE P hp S
  exact integrateBridge i E P S hi hE (h E hE P hp S)
theorem chargeEarly (h6 : earlyGoal 6) (h7 : earlyGoal 7) (h8 : earlyGoal 8) :
    amount 6 (fullEarlier lawTrim 6) + amount 7 (fullEarlier lawTrim 7) + amount 8 (fullEarlier lawTrim 8) ≤
    amount 6 (fourthEarlier 6) + amount 7 (fourthEarlier 7) + amount 8 (fourthEarlier 8) + 483421/10^9 :=
  chargeJoint (estimateEarly 6 (by decide) (by decide) h6)
    (estimateEarly 7 (by decide) (by decide) h7) (estimateEarly 8 (by decide) (by decide) h8)
#print axioms chargeEarly
end Window
end
end Short2755.Primary.TrioCross
