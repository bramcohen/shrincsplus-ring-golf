import Uniform2754ChainRadiusProofJointShiftLightLink
import Uniform2754ChainRadiusProofJointShiftFirstSum
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000
section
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

section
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



open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)


open Paired.Duty.Numeric







open _root_.AgeWords

theorem agePacked (u b q bits V : ℕ) (v : Marked → ℕ) (y : Marked)
    (hy : y ∈ (allMarked q).image young)
    (h : ∀ z ≤ ageLimit q y, ∀ t ≤ min z 1, AgeWords.sample V z t = v (withOld y z t)) :
    AgeWords.packed q bits (2*(den u b/4096)) (num u b) (ageLimit q y)
        y.base.two y.two V = packedInput u b q v y (2^bits) := by
  have ht : y.two ≤ 1 := ((markedYoung q y).mp hy).1.2.2.2.2.2.1
  have e : y.two ≠ 3 := by omega
  have f : y.two ≠ 2 := by omega
  rw [AgeWords.packed, packedInput]
  simp only [ageNumber,slotEq,one_mul]
  have eq : ∀ z ∈ range (ageLimit q y + 1), ∀ t ∈ range (min z 1 + 1),
      AgeWords.sample V z t = v (withOld y z t) :=
    fun z hz t ht => h z (Nat.le_of_lt_succ (mem_range.mp hz)) t (Nat.le_of_lt_succ (mem_range.mp ht))
  have ev (A B S : ℕ) :
      ageHorner A B S (AgeWords.sample V) (ageLimit q y) =
      ageHorner A B S (fun z t => v (withOld y z t)) (ageLimit q y) := by
    rw [hornerEq,hornerEq]
    exact sum_congr rfl fun z hz => sum_congr rfl fun t ht => by rw [eq z hz t ht]
  rw [ev]
  simp only [yellowTerm,Paired.Duty.start,Paired.Duty.erased,Paired.Duty.eraseThree,
    Paired.palette,Paired.Duty.RefinedGate.trim, if_neg e, if_neg f]
  simp [gateWord,linearAge,rateUnit,Paired.enter,e,f,min_comm y.two,← Nat.mul_assoc]
  <;> ac_rfl

theorem agePackedRead (u b q bits V r : ℕ) (v : Marked → ℕ) (y : Marked)
    (hy : y ∈ (allMarked q).image young)
    (h : ∀ z ≤ ageLimit q y, ∀ t ≤ min z 1, AgeWords.sample V z t = v (withOld y z t))
    (hs : packedInput u b q v y 1 < 2^bits) :
    AgeWords.read bits r (AgeWords.packed q bits (2*(den u b/4096)) (num u b)
        (ageLimit q y) y.base.two y.two V) = groupedWord u b q (allMarked q) v y r := by
  rw [natRead,agePacked u b q bits V v y hy h,←packedInputEq _ _ _ _ _ _ hy,ageEq]
  exact groupRead _ _ _ _ _ _ _ _ (by rwa [←ageEq,packedInputEq _ _ _ _ _ _ hy])
#print axioms agePackedRead
end Reuse
end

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



open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)


open Paired.Duty.Numeric







open _root_.AgeWords


def slotBits (q h : ℕ) (y : Marked) := 198 + h*(ageLimit q y + y.base.two)

def incoming (q u b h : ℕ) (y : Marked) (V : ℕ) (r : ℕ) : ℕ :=
  let bits := slotBits q h y
  AgeWords.read bits r (AgeWords.packed q bits (2*(den u b/4096)) (num u b) (ageLimit q y)
    y.base.two y.two V)

def Guard (u b h : ℕ) :=
  let x := 2*(den u b/4096)
  1+2*x+x ≤ 2^h ∧ 1+num u b+num u b ≤ 2^h

def Stored (q : ℕ) (v V : Marked → ℕ) :=
  ∀ y ∈ (allMarked q).image young, ∀ z ≤ ageLimit q y, ∀ t ≤ min z 1,
    AgeWords.sample (V y) z t = v (withOld y z t)

theorem incomingEq (q u b h : ℕ) (y : Marked) (v V : Marked → ℕ)
    (hq : q ≤ 28) (hy : y ∈ (allMarked q).image young)
    (hg : Guard u b h) (hs : Stored q v V) :
    incoming q u b h y (V y) = groupedInput u b q v y := by
  rw [groupedInput,packedInputRead _ _ _ _ _ hy]
  funext r
  apply agePackedRead _ _ _ _ _ _ _ _ hy (hs y hy)
  have hs0 := agePacked u b q 0 (V y) v y hy (hs y hy)
  rw [pow_zero] at hs0
  rw [←hs0]
  exact lightBound _ _ _ _ _ _ _ _ (by unfold ageLimit;omega) hg.1 hg.2

def lightStage (C R h : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (b : Fin 11) (V : Marked → ℕ) :=
  let u := Event.width i
  let G := slicedRoll C u q (fun k _ w => WideFinal.invoice C R i q d k false w) (7-(b.val+1))
  ∑ y ∈ (allMarked q).image young, ∑ n ∈ range (q+1),
    slicedCost C u b.val q (Paired.Duty.start y) false false (incoming q u b.val h y (V y)) G n

theorem lightStageEq (C R h : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (b : Fin 11)
    (v V : Marked → ℕ) (hq : q ≤ 28) (hg : Guard (Event.width i) b.val h) (hs : Stored q v V) :
    lightStage C R h i q d b V = groupedStage C R i q d b v := by
  unfold lightStage groupedStage
  dsimp only
  refine sum_congr rfl fun y hy => ?_
  rw [incomingEq q _ _ h y v V hq hy hg hs]

#print axioms lightStageEq
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
