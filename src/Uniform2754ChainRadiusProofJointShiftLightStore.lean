import Uniform2754ChainRadiusProofJointShiftLightStage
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


def encodePair (f : ℕ → ℕ → ℕ) (z v : ℕ) :=
  f z 0 % (2^192) + 2^192*(f z 1 % (2^192) + 2^192*v)

def encodeFrom (f : ℕ → ℕ → ℕ) (z : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => encodePair f z (encodeFrom f (z+1) n)

theorem dropPair (f : ℕ → ℕ → ℕ) (z v : ℕ) :
    encodePair f z v / 2^384 = v := by
  rw [encodePair,show (2:ℕ)^384=2^192*2^192 by rfl,←Nat.div_div_eq_div_mul]
  simp only [Nat.add_mul_div_left _ _ (show (0:ℕ)<2^192 by decide),
    Nat.div_eq_of_lt (Nat.mod_lt _ (show (0:ℕ)<2^192 by decide)),Nat.zero_add]

theorem encodeSample (f : ℕ → ℕ → ℕ) (n j z t : ℕ) (hz : z<n) (ht : t≤1) :
    AgeWords.sample (encodeFrom f j n) z t = f (j+z) t % 2^192 := by
  induction n generalizing j z with
  | zero => omega
  | succ n ih =>
    rw [encodeFrom]
    cases z with
    | zero =>
      rcases (show t=0 ∨ t=1 by omega) with rfl|rfl <;>
        simp [AgeWords.sample,Nat.shiftRight_eq_div_pow,encodePair,Nat.add_mul_mod_self_left,
          Nat.add_mul_div_left]
    | succ z =>
      rw [AgeWords.sample,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.mul_succ,add_comm (384*z),pow_add,
        ←Nat.div_div_eq_div_mul,dropPair,show j+(z+1)=j+1+z by omega]
      simpa only [AgeWords.sample,Nat.shiftRight_eq_div_pow] using ih (j+1) z (by omega)

def encodeYoung (q : ℕ) (v : Marked → ℕ) (y : Marked) :=
  encodeFrom (fun z t => v (withOld y z t)) 0 (ageLimit q y+1)

theorem encodeStored (q : ℕ) (v : Marked → ℕ)
    (hv : ∀ y ∈ (allMarked q).image young, ∀ z ≤ ageLimit q y, ∀ t ≤ min z 1,
      v (withOld y z t) < 2^192) :
    Stored q v (encodeYoung q v) := by
  intro y hy z hz t ht
  rw [encodeYoung,encodeSample _ _ _ _ _ (by omega) (by omega),zero_add,
    Nat.mod_eq_of_lt (hv y hy z hz t ht)]

abbrev Population := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ

def fitsColumn (q : ℕ) (f : Population) (k : ℕ) :=
  (List.range (q-k+1)).all fun x =>
    (List.range (q-k-x+1)).all fun y =>
      (List.range (min x 1+1)).all fun a =>
        (List.range (min y 1+1)).all fun b =>
          (List.range (q-k-x-y+1)).all fun z =>
            (List.range (min z 1+1)).all fun t =>
              decide (f k x y z a b t < 2^192)

def asMarked (f : Population) (s : Marked) :=
  f s.base.lit s.base.one s.base.two s.base.three s.one s.two s.three

theorem columnStored (q : ℕ) (f : Population)
    (g : ∀ k ≤ q, fitsColumn q f k = true) :
    Stored q (asMarked f) (encodeYoung q (asMarked f)) := by
  apply encodeStored
  rintro ⟨⟨k,x,y,w⟩,a,b,c⟩ hy z hz t ht
  have h := ((markedYoung _ _).mp hy).1
  simp only [Sound,Counts.size] at h
  simp only [ageLimit] at hz
  have v := g k (by omega)
  simp only [fitsColumn,List.all_eq_true,List.mem_range,decide_eq_true_eq] at v
  exact v x (by omega) y (by omega) a (by omega) b (by omega) z (by omega) t (by omega)

theorem fastStage (C R h : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (b : Fin 11)
    (f : Population) (hq : q ≤ 28) (hg : Guard (Event.width i) b.val h)
    (g : ∀ k ≤ q, fitsColumn q f k = true) :
    lightStage C R h i q d b (encodeYoung q (asMarked f)) =
      groupedStage C R i q d b (asMarked f) :=
  lightStageEq _ _ _ _ _ _ _ _ _ hq hg (columnStored q f g)

#print axioms fastStage
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
