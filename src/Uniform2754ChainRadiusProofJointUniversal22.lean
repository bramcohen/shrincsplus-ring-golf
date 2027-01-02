import Uniform2754ChainRadiusProofJointCaps22
import Uniform2754ChainRadiusProofJointPay22
import Uniform2754ChainRadiusProofJointEmpty22
import Uniform2754ChainRadiusProofJointBatchedAll22
import Uniform2754ChainRadiusProofJointHalf22
import Uniform2754ChainRadiusProofJointBatched22
import Uniform2754ChainRadiusProofJointLaneLift
import Uniform2754ChainRadiusProofJointFactor22
import Uniform2754ChainRadiusProofJointLaneBasis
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
section
open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair
namespace Joint
open Bands.Cohorts.ChainRim
theorem pilotMask22 : ({0} : Mask) ∈ Bands.first 0 := by decide +kernel

theorem pilotPossible22 : Possible 22 0 ⟨8,0,4,3,0,2,2⟩ 6 0 freq22 := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro c hc
  simp [ten] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    unfold permitted <;> decide +kernel

#print axioms pilotMask22
#print axioms pilotPossible22
end Joint
end LatePair
end Duty
end

section
open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair
namespace Joint
open _root_.RadiusMini.R22Grid
set_option exponentiation.threshold 320000
set_option maxHeartbeats 7000000

theorem boundedRead22 {w : Window} {E L : ℕ} {freq : Code → ℕ}
    (ok : Possible 22 0 w E L freq) (eb : mass freq (fun _ => 1) = 8)
    (ea : mass freq (fun c => c.2.2.2) = 0) :
    readPrice 8 _root_.RadiusMini.R22Grid.weight freq _root_.RadiusMini.R22Grid.radix ≤
      _root_.RadiusMini.R22Grid.top (tierSize freq 2) (tierSize freq 3) := by
  have h0 : tierSize freq 1 = 0 := by rw [←ea];simp [tierSize,mass,ten,tier]
  have bit (v : ℕ) (hv : v ≤ 1) : ∃ b : Bool, v = b.toNat := by
    cases v with
    | zero => exact ⟨false,rfl⟩
    | succ v => have : v=0 := by omega
                subst v
                exact ⟨true,rfl⟩
  obtain ⟨a,ha⟩ := bit _ (ok.marks (4,0,4,0) (by decide) (by decide) (by decide) (by decide)).1
  obtain ⟨b,hb⟩ := bit _ (ok.marks (8,0,8,0) (by decide) (by decide) (by decide) (by decide)).1
  obtain ⟨c,hc⟩ := bit _ (ok.marks (1,0,4,0) (by decide) (by decide) (by decide) (by decide)).1
  obtain ⟨d,hd⟩ := bit _ (ok.marks (1,0,8,0) (by decide) (by decide) (by decide) (by decide)).1
  obtain ⟨s,_,ty,tz⟩ := sizes freq
  have main : freq (1,0,1,0) = 8 - tierSize freq 2 - tierSize freq 3 := by omega
  have one : freq (1,0,2,0) = tierSize freq 3 - c.toNat - d.toNat := by omega
  have two : freq (2,0,2,0) = tierSize freq 2 - a.toNat - b.toNat := by omega
  have e : reverseTable 232 _root_.RadiusMini.R22Grid.weight _root_.RadiusMini.R22Grid.radix = rev :=
    listSums _ _
  unfold readPrice
  rw [show 29*8 = (232:ℕ) by decide,e]
  simp only [coldGroups,coldCodes,List.map_cons,List.map_nil,groupOf,ha,hb,hc,hd,main,one,two]
  exact _root_.RadiusMini.R22Grid.band ⟨tierSize freq 2,by omega⟩ ⟨tierSize freq 3,by omega⟩
    (show tierSize freq 2+tierSize freq 3≤8 by omega) a b c d
    (show a.toNat + b.toNat ≤ tierSize freq 2 by omega)
    (show c.toNat + d.toNat ≤ tierSize freq 3 by omega)
#print axioms boundedRead22
end Joint
end LatePair
end Duty
end

section
open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair
namespace Joint
open _root_.RadiusMini.Trial
open Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option exponentiation.threshold 300000
set_option maxHeartbeats 5000000

def lump (p : ℕ) (m : Fin 16) (u : ℕ) :=
  WarmCore.amount (WarmCore.Pilot.val p) (m.val*(8+p+1)+u) * 2048^u

def mixedBase (p : ℕ) (m : Fin 16) (j : ℕ) :=
  ∑ u ∈ range (8+p+1), lump p m u * sleepy (bare u) (8+p-u) (8+p-u) j

theorem mixedBaseEq (p : ℕ) (m : Fin 16) (j : ℕ) (hp : p ≤ 6) (hj : j ≤ 14-p) :
    mixedBase p m j = baseMix p m j := by
  rw [mixedBase,baseMix,_root_.RadiusMini.Trial.add,←listSums]
  refine sum_congr rfl fun u hu => ?_
  rw [mem_range] at hu
  split
  · rename_i h
    rw [whenHigh h];rfl
  rw [sameSleep (by omega) (by omega)]
  rfl

theorem liftedMix (p D a j : ℕ) (m : Fin 16) (hp : p+D ≤ 8) (ha : a ≤ 6) (hj : j ≤ D+a) :
    mixF m p D a j =
      2048^66 * liftRow 8 (liftRow 1 (mixedBase p m) (8-p-D)) (6-a) j := by
  have h1 : liftRow 1 (mixedBase p m) (8-p-D) =
      fun j => ∑ u ∈ range (8+p+1),
        liftRow 1 (fun i => lump p m u * sleepy (bare u) (8+p-u) (8+p-u) i) (8-p-D) j := by
    funext i
    exact liftSum _ _ _ _ _
  rw [mixF,_root_.RadiusMini.Trial.add,←listSums,h1,liftSum,mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [mem_range] at hu
  have pull (a : ℕ) (f : ℕ → ℕ) : liftRow 1 (fun i => a * f i) (8-p-D) =
      fun i => a * liftRow 1 f (8-p-D) i := by funext i;exact liftMul ..
  have eq : _root_.RadiusMini.Trial.price p D u a j =
      sleepy (bare u) (22-u-(D+a)) (14+p-u-a) j := by
    rw [_root_.RadiusMini.Trial.price]
    split
    · rename_i h;rw [whenHigh h];rfl
    exact (sameSleep (by omega) (by omega) _).symm
  rw [eq,pull _ (fun i => sleepy (bare u) (8+p-u) (8+p-u) i),
    liftMul _ _ _ (6-a) j,←overEight,
    show 8+p-u+(8-p-D)+(6-a)=22-u-(D+a) by omega,show 8+p-u+(6-a)=14+p-u-a by omega]
  unfold lump
  rw [pow_add]
  ring
#print axioms liftedMix
end Joint
end LatePair
end Duty
end

section
section
open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair
namespace Joint
open _root_.RadiusMini.Trial _root_.Uniform2754.Small.Packed Polynomial
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 300000

theorem viaBasis (p D B : ℕ) (m : Fin 16) (hp : p ≤ 6) (hd : D ≤ 8-p) :
    basisPack 6 D (8-p-D) (fun a j => foldedC m p D j a) (mixedBase p m) B =
    built B p D m := by
  have e : 6+D+(8-p-D)=14-p := by omega
  simp only [basisPack,built,sumJet,e,_root_.RadiusMini.Trial.add,←listSums,downEq]
  refine congrArg (fun x : ℕ => x * (2048 * B + 1) ^ (8-p-D)) (congrArg₂ (· * ·) ?_ ?_)
  · refine sum_congr rfl fun a _ => ?_
    rw [halfReverse]
  refine sum_congr rfl fun j hj => ?_
  rw [mixedBaseEq _ _ _ hp (Nat.le_of_lt_succ (mem_range.mp hj))]

theorem batchedEq (p D : ℕ) (m : Fin 16) (hp : p ≤ 6) (hd : D ≤ 8-p)
    (h : built 1 p D m < _root_.RadiusMini.Trial.base) :
    rowC p D m = batched p D m := by
  let g := fun a j => foldedC m p D j a
  let P := basisPoly 6 D (8-p-D) g (mixedBase p m)
  have ev (B : ℕ) : P.eval B = built B p D m :=
    (basisEval _ _ _ _ _ _).trans (viaBasis p D B m hp hd)
  have fit : P.eval 1 < _root_.RadiusMini.Trial.base := (ev _).trans_lt h
  have eq := polynomial_limb _ _ fit (14-p)
  rw [ev] at eq
  rw [batched,←show limb _root_.RadiusMini.Trial.base
      (built _root_.RadiusMini.Trial.base p D m) (14-p) =
      built _root_.RadiusMini.Trial.base p D m / _root_.RadiusMini.Trial.base^(14-p) %
        _root_.RadiusMini.Trial.base by rfl,eq]
  unfold P
  rw [show 14-p=6+D+(8-p-D) by omega,basisCoeff,sum_mul]
  simp only [rowC,_root_.RadiusMini.Trial.add,←listSums,downEq]
  refine sum_congr rfl fun a ha => ?_
  rw [mem_range] at ha
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [liftedMix p D a j m (by omega) (by omega) (by omega)]
  unfold g
  ring

theorem packedPayment (p : ℕ) (hp : p ≤ 6) (D : ℕ) (hl : 2 ≤ D) (hd : D ≤ 8-p) :
    _root_.RadiusMini.Trial.ok p D := by
  obtain ⟨h,v⟩ := batchAll p hp D hl hd
  have eq : rowC p D = batched p D := funext fun m => batchedEq _ _ _ hp hd (h m)
  rw [reduced p D (by omega),eqC,okC,totalC,eq]
  exact v
#print axioms packedPayment
end Joint
end LatePair
end Duty
end

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair
namespace Joint
open Bands.Cohorts.ChainRim
set_option exponentiation.threshold 320000
theorem payments22 (p : ℕ) (hp : p≤6) (D : ℕ) (hl : 2≤D) (hd : D≤8-p) :
    _root_.RadiusMini.Trial.ok p D := by
  exact packedPayment p hp D hl hd

theorem done22 :
    histTotal 22 16 0 {0} freq22 8 0 ≤ (_root_.RadiusMini.R22Grid.answer:ℚ) / ((2^320 : ℕ):ℚ) :=
  ceiling22 pilotPossible22 pilotMask22 (fromPayments payments22)
theorem upper22 :
    histTotal 22 16 0 {0} freq22 8 0 ≤ (33110271504962765 : ℚ) / 10^25 := by
  refine done22.trans ?_
  norm_num [_root_.RadiusMini.R22Grid.answer]

#print axioms done22
#print axioms upper22
end Joint
end LatePair
end Duty
end

section
open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair
namespace Joint
open Bands.Cohorts.ChainRim
open _root_.RadiusMini.R22Grid
set_option exponentiation.threshold 32768

theorem coldWide22 {freq : Code → ℕ} {w : Window} {E L : ℕ} (ok : Possible 22 0 w E L freq)
    (eb : mass freq (fun _ => 1) = 8) (ea : mass freq (fun c => c.2.2.2) = 0)
    (hl : ({0} : Mask) ∈ Bands.first 0) (M : Table 22 0 {0} 8 0 8 0)
    (R : ℕ → Fin 16 → ℕ → ℕ)
    (rank : ∀ p ≤ 6, ∀ i j, j ≤ 8+p →
      finalCost HistU16B8N1.catalogue 8 (2^500) (8+p) p 0 j i ≤ R p i j)
    (pay : ∀ p ≤ 6, ∀ D, 2 ≤ D → D ≤ 8-p → gridFee R p D * 2^320 ≤
      _root_.RadiusMini.R22Grid.weight (29*D+p) * common (2^500) 22) :
    histTotal 22 16 0 {0} freq 8 0 ≤ (readPrice 8 _root_.RadiusMini.R22Grid.weight freq _root_.RadiusMini.R22Grid.radix : ℚ) / ((2^320 : ℕ):ℚ) := by
  have small := eb.le.trans (show 8 ≤ 28 by decide)
  rw [shareTable ok (by decide) 16 {0} 8 0 8 0 eb ea (by decide) M]
  have safe : (∑ i ∈ range (29*8+1), _root_.RadiusMini.R22Grid.weight i)*2^128 ≤ _root_.RadiusMini.R22Grid.radix := by
    rw [listSums]
    exact _root_.RadiusMini.R22Grid.price.1
  have h : freq (2,1,2,1) = 0 ∧ freq (4,1,4,1) = 0 ∧ freq (8,0,8,1) = 0 := by
    simp [mass,ten] at ea
    omega
  have h1 : hotGroups freq = hotGroups freq22 := by
    simp only [hotGroups,hotCodes,List.map_cons,List.map_nil,groupOf,h.1,h.2.1,h.2.2]
    rfl
  have h2 : quietGroups freq = quietGroups freq22 := by
    simp only [quietGroups,h.1,h.2.1,h.2.2]
    rfl
  refine transfer 8 0 freq small _ _ _ (by positivity) (by unfold _root_.RadiusMini.R22Grid.radix; positivity)
    _root_.RadiusMini.R22Grid.weight safe ?_
  intro i _
  refine (mul_le_mul_of_nonneg_right
    (numericUpper (unit:=2^500) (by positivity) (by decide) (by decide) hl 16 8 8 0
      (by decide) (by decide) _ small M i) (Nat.cast_nonneg _)).trans ?_
  rw [h1,h2,entry22]
  split
  · rename_i bounded
    have hpos : 0 < (common (2^500) 22 : ℚ) := by
      unfold common Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.denominator MenuDP.precision
      positivity
    have hh : directTable (2^500) 22 0 {0} 8 8 0 (i%29) 0 true (i/29) 0 * 2^320 ≤
        _root_.RadiusMini.R22Grid.weight (29*(i/29)+i%29) * common (2^500) 22 := by
      by_cases lo : i/29 ≤ 1
      · rw [free22 _ _ _ lo,zero_mul]
        exact Nat.zero_le _
      have hp : i%29 ≤ 6 := by clear * - bounded lo; omega
      have hD : 2 ≤ i/29 := Nat.lt_of_not_ge lo
      exact (Nat.mul_le_mul_right _ (gridLe R rank (i%29) hp (i/29))).trans
        (pay (i%29) hp (i/29) hD bounded.2)
    rw [show 29*(i/29)+i%29=i by clear * - i; omega] at hh
    rw [numericTable,div_mul_eq_mul_div,div_le_iff₀ hpos]
    exact_mod_cast hh
  rw [zero_mul]
  exact Nat.cast_nonneg _


#print axioms coldWide22
end Joint
end LatePair
end Duty
end

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair
namespace Joint
open Bands.Cohorts.ChainRim
open _root_.RadiusMini.R22Grid
set_option exponentiation.threshold 320000
variable {w : Window} {E L : ℕ} {freq : Code → ℕ}

theorem profile22 (ok : Possible 22 0 w E L freq)
    (eb : mass freq (fun _ => 1) = 8) (ea : mass freq (fun c => c.2.2.2) = 0) :
    histTotal 22 16 0 {0} freq 8 0 ≤
      (readPrice 8 _root_.RadiusMini.R22Grid.weight freq _root_.RadiusMini.R22Grid.radix : ℚ) / ((2^320 : ℕ):ℚ) :=
  coldWide22 ok eb ea pilotMask22 (tableDefault 22 0 {0} 8 0 8 0)
    compressedRank22 Narrow.Carry.pilotRank (fromPayments payments22)

theorem aggregate22 (ok : Possible 22 0 w E L freq)
    (eb : mass freq (fun _ => 1) = 8) (ea : mass freq (fun c => c.2.2.2) = 0) :
    histTotal 22 16 0 {0} freq 8 0 ≤
      (_root_.RadiusMini.R22Grid.top (tierSize freq 2) (tierSize freq 3) : ℚ) / ((2^320 : ℕ):ℚ) :=
  (profile22 ok eb ea).trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (boundedRead22 ok eb ea)) (by positivity))

theorem allFour22 (ok : Possible 22 0 w E L freq)
    (eb : mass freq (fun _ => 1) = 8) (ea : mass freq (fun c => c.2.2.2) = 0)
    (hy : w.y ≤ 4) (hz : w.z ≤ 4) :
    histTotal 22 16 0 {0} freq 8 0 ≤ (37053927622438089 : ℚ) / 10^25 := by
  refine (aggregate22 ok eb ea).trans ?_
  have h : tierSize freq 2 ≤ 4 ∧ tierSize freq 3 ≤ 4 :=
    ⟨ok.warm.trans hy,(show tierSize freq 3 ≤ w.z from ok.cold).trans hz⟩
  rw [_root_.RadiusMini.R22Grid.top,if_pos h]
  norm_num [_root_.RadiusMini.R22Grid.narrow]

theorem universal22 (ok : Possible 22 0 w E L freq)
    (eb : mass freq (fun _ => 1) = 8) (ea : mass freq (fun c => c.2.2.2) = 0) :
    histTotal 22 16 0 {0} freq 8 0 ≤ (37876278258560773 : ℚ) / 10^25 := by
  refine (aggregate22 ok eb ea).trans ?_
  unfold _root_.RadiusMini.R22Grid.top
  split <;> norm_num [_root_.RadiusMini.R22Grid.narrow,_root_.RadiusMini.R22Grid.wide]
#print axioms allFour22
#print axioms universal22
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
