import Uniform2754ChainRadiusProofJointShiftLightLink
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


theorem hornerBound (A B S D M : ℕ) (v : ℕ → ℕ → ℕ) (n : ℕ)
    (a : A ≤ D) (b : B ≤ D) (s : S ≤ D) (h : ∀ z t, v z t ≤ M) :
    ageHorner A B S v n ≤ (2*n+1)*M*D^n := by
  induction n with
  | zero => simpa [ageHorner] using h 0 0
  | succ n ih =>
    rw [ageHorner]
    refine (Nat.add_le_add (Nat.mul_le_mul s ih) (Nat.mul_le_mul (Nat.pow_le_pow_left a n)
      (Nat.add_le_add (Nat.mul_le_mul (h _ _) a) (Nat.mul_le_mul (h _ _) b)))).trans ?_
    exact le_of_eq (by rw [pow_succ]; ring)

theorem boundSlot (q a b h : ℕ) (u : 1 + a + b ≤ 2^h) : AgeWords.slot q 0 a b 1 ≤ 2^h := by
  simpa [AgeWords.slot] using u

theorem lightBound (q x u n y t V h : ℕ) (hn : n ≤ 28) (hu : 1+2*x+x ≤ 2^h)
    (hv : 1+u+u ≤ 2^h) :
    AgeWords.packed q 0 x u n y t V < 2^(198+h*(n+y)) := by
  have a : linearAge q 0 x x ≤ 2^h := by simpa [linearAge] using (show 1+x+x ≤ 2^h by omega)
  have b : linearAge q 0 (2*x) x ≤ 2^h := by simpa [linearAge] using hu
  have c : linearAge q 0 u u ≤ 2^h := by simpa [linearAge] using hv
  have d := boundSlot q 0 x h (by omega)
  have e := boundSlot q 0 (2*x) h (by omega)
  have w := hornerBound _ _ _ _ (2^192) (AgeWords.sample V) n a b c
    (fun z t => (Nat.mod_lt _ (by positivity : 0 < 2^192)).le)
  rw [AgeWords.packed,foldAgeEq]
  refine lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul w (Nat.pow_le_pow_left d _))
    (Nat.pow_le_pow_left e _)) ?_
  rw [Nat.mul_assoc ((2*n+1)*2^192) _ _,←pow_add,Nat.mul_assoc,←pow_add,
      show n+(y-min y t)+min y t=n+y by omega,pow_add 2 198,pow_mul]
  exact Nat.mul_lt_mul_of_pos_right (by norm_num <;> omega) (by positivity)

#print axioms lightBound
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
