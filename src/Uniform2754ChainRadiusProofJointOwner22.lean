import Uniform2754ChainRadiusProofJointBias22
import Alias29ContactsPairThin
import Uniform2754ChainRadiusProofJointTilt22
import Uniform2754ChainRadiusProofJointAllStays22
import Uniform2754ChainRadiusProofJointMixedBatch22
import Uniform2754ChainRadiusProofJointMixedProof22
import Uniform2754ChainRadiusProofJointMixedBatch22x0
import Uniform2754ChainRadiusProofJointMixedBatch22x1
import Uniform2754ChainRadiusProofJointMixedBatch22x2
import Uniform2754ChainRadiusProofJointMixedBatch22x3
import Uniform2754ChainRadiusProofJointMixedBatch22x4
import Uniform2754ChainRadiusProofJointMixedBatch22x5
import Uniform2754ChainRadiusProofJointMixedBatch22x6
import Uniform2754ChainRadiusProofJointMixedBatch22x7
import Uniform2754ChainRadiusProofJointMixedBatch22x8
import Uniform2754ChainRadiusProofJointMixedBatch22x9
import Uniform2754ChainRadiusProofJointMixedBatch22x10
import Uniform2754ChainRadiusProofJointMixedBatch22x11
import Uniform2754ChainRadiusProofJointMixedBatch22x12
import Uniform2754ChainRadiusProofJointMixedBatch22x13
import Uniform2754ChainRadiusProofJointMixedBatch22x14
import Uniform2754ChainRadiusProofJointMixedFlow22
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
open _root_.Alias29.Radix _root_.RadiusMini.Bias
open Paired.Duty
set_option maxRecDepth 36000
set_option exponentiation.threshold 200000

theorem signs22 : ∀ x : Masks.Mask,
    (∑ m ∈ Paired.Duty.selected 0 false false,orientInt m x * (multiplier m : ℤ)) =
      _root_.RadiusMini.Bias.signed (x 0) (x 1) (x 2) (x 3) := by
  decide +kernel

def scalePack22 (k e : ℕ) (v : Bool)
    (a : FullEvidence 16 7 k (amounts k e) ∅) :=
  ∑ m ∈ Paired.Duty.selected 0 false false,
    Paired.whole 16 7 k (amounts k e) ∅ v m a * multiplier m

theorem packBias22 (k e : ℕ) (v : Bool) (R : ℕ) :
    atPower k e v R =
    _root_.Alias29.Radix.pack R (scalePack22 k e v) (Paired.indexOf 16 7 k (amounts k e) ∅) := by
  let n := amounts k e
  have raw (m : Mask) :
      integralCode 16 7 k n ∅ v m R =
        (_root_.Alias29.Radix.pack R (Paired.whole 16 7 k n ∅ v m) (Paired.indexOf 16 7 k n ∅):ℤ) := by
    have g := (panelInt 16 7 k n ∅ v m R).trans (Paired.powerPanel 16 7 k n ∅ v m R)
    exact_mod_cast g
  have unpacked :
      (_root_.Alias29.Radix.pack R (scalePack22 k e v) (Paired.indexOf 16 7 k n ∅):ℤ) =
        ∑ m ∈ Paired.Duty.selected 0 false false,
          integralCode 16 7 k n ∅ v m R * (multiplier m : ℤ) := by
    simp only [raw,_root_.Alias29.Radix.pack,scalePack22,sum_mul,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]
    rw [sum_comm]
    refine sum_congr rfl fun m _ => sum_congr rfl fun i _ => ?_
    exact mul_right_comm _ _ _
  have collapse :
      (_root_.Alias29.Radix.pack R (scalePack22 k e v) (Paired.indexOf 16 7 k n ∅):ℤ) =
      ∑ y : Fin (Paths.radix 7), ∑ x : Masks.Mask,
        _root_.RadiusMini.Bias.signed (x 0) (x 1) (x 2) (x 3) * (Paired.codeTerm 16 7 k n ∅ v (Paired.testRank 7 y x) R:ℤ) := by
    rw [unpacked]
    simp only [integralCode,sum_mul,←signs22]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun m _ => ?_
    exact mul_right_comm _ _ _
  unfold _root_.RadiusMini.Bias.atPower
  rw [←Int.toNat_natCast (_root_.Alias29.Radix.pack R _ _),Paired.RapidRank.totalLite,collapse]
  apply congrArg Int.toNat
  symm
  apply Paired.projectBounded 7 (fun t x =>
    _root_.RadiusMini.Bias.signed (x 0) (x 1) (x 2) (x 3) * (Paired.codeTerm 16 7 k n ∅ v t R:ℤ))
  intro t ht
  have eq : masksEquiv ∅ = fun _ => false := by funext i;simp [masksEquiv]
  simp only [Paired.manualEq 16 7 k n v t R ∅ ht,eq,Paired.RapidRank.calcTermEq,
    ←Paired.RapidRank.termLite]
  change _root_.RadiusMini.Bias.orient (t 0) (t 1) (t 2) (t 3) * _ = _
  split
  · rename_i z; rw [z,zero_mul]
  rfl

theorem unitBias22 (k e : ℕ) (v : Bool) (h : populationSize k (amounts k e) = 14) :
    markedPrice22 k (amounts k e) v = _root_.RadiusMini.Bias.one k e v := by
  have hi : 8 < populationSize k (amounts k e) + 1 := by rw [h];decide
  let Z := atPower k e v 1 + 1
  change _ = _root_.Alias29.Radix.unpack Z (atPower k e v Z) 8
  have bound : (∑ s,scalePack22 k e v s) < Z := by
    unfold Z
    rw [packBias22]
    simp [_root_.Alias29.Radix.pack]
  rw [packBias22,_root_.Alias29.Radix.recover _ _ _ _ (Paired.indexBound _ _ _ _ _) bound 8 hi]
  simp only [markedPrice22,Paired.recoverWhole _ _ _ _ _ _ _ _ hi,_root_.Alias29.Radix.atDegree,scalePack22,sum_mul]
  rw [sum_comm]
#print axioms unitBias22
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
open _root_.RadiusMini.Bias Paired.Duty

def bucket22 (k e : ℕ) (v : Bool) (s : ℕ) :=
  let Z := atPower k e v 1 + 1
  _root_.Alias29.Radix.unpack Z (atPower k e v Z) s

theorem bucket22_eq (k e : ℕ) (v : Bool) (h : populationSize k (amounts k e) = 14)
    (s : ℕ) (hs : s ≤ 14) :
    (∑ m ∈ Paired.Duty.selected 0 false false,
      unitCoeff 16 7 k (amounts k e) ∅ v m s * multiplier m) = bucket22 k e v s := by
  have hi : s < populationSize k (amounts k e) + 1 := by rw [h];omega
  let Z := atPower k e v 1 + 1
  change _ = _root_.Alias29.Radix.unpack Z (atPower k e v Z) s
  have bound : (∑ x,scalePack22 k e v x) < Z := by
    unfold Z
    rw [packBias22]
    simp [_root_.Alias29.Radix.pack]
  rw [packBias22,_root_.Alias29.Radix.recover _ _ _ _ (Paired.indexBound _ _ _ _ _) bound s hi]
  simp only [Paired.recoverWhole _ _ _ _ _ _ _ _ hi,_root_.Alias29.Radix.atDegree,scalePack22,sum_mul]
  rw [sum_comm]

def dot22 (k e : ℕ) (v : Bool) (W : ℕ → ℕ → ℕ) (freq : Code → ℕ) :=
  (∑ s ∈ range 15, (bucket22 k e v s:ℚ) * (rawAt22 W freq s/1000000)) / 23120^15

theorem sumTicket22 (k e : ℕ) (v : Bool) (W : ℕ → ℕ → ℕ) (freq : Code → ℕ)
    (h : populationSize k (amounts k e) = 14) (t : ℕ) :
    (∑ m ∈ Paired.Duty.selected 0 false false,
      Paired.ticketPrice 16 7 k (amounts k e) ∅ v m (allAt22 W freq m t)) =
        dot22 k e v W freq := by
  have d : commonUnit 7 k (amounts k e) = 23120^15 := by
    unfold commonUnit
    rw [h,show Paths.radix 7=1445 by decide]
    norm_num
  simp only [Paired.unitEq,h,d,←sum_div,dot22]
  rw [sum_comm]
  refine congrArg (fun x : ℚ => x / 23120^15) (sum_congr rfl fun s hs => ?_)
  have hle : s ≤ 14 := Nat.le_of_lt_succ (mem_range.mp hs)
  rw [←bucket22_eq _ _ _ h _ hle,Nat.cast_sum,sum_mul]
  refine sum_congr rfl fun m _ => ?_
  rw [allAt22,if_pos hle,Nat.cast_mul,mul_assoc]

theorem billSum22 (k e : ℕ) (W : ℕ → ℕ → ℕ) (freq : Code → ℕ)
    (h : populationSize k (amounts k e) = 14) :
    billEnd 16 k (amounts k e) 0 false false (allAt22 W freq) =
      (dot22 k e true W freq + dot22 k e false W freq) / 2 := by
  simp only [billEnd,noDue22,endTicket,Paired.resolve,Finset.not_nonempty_empty,if_false,
    sum_add_distrib,←sum_div,sum_sub_distrib,sumTicket22 k e _ W freq h]
  ring

theorem weightedStay22 {w : Window} {g : Fin 22 → Status} {p : Paired.Pick (Fin 22)}
    (h : Tagged 7 g w) (hp : Paired.weight g 16 7 p ≠ 0)
    (eb : mass (pickFrequency 0 g p) (fun _ => 1) = 8)
    (ea : mass (pickFrequency 0 g p) (fun c => c.2.2.2) = 0)
    (W : ℕ → ℕ → ℕ) (fc : ∀ s ≤ 14, Forecast22 W s) :
    terminalPanel 16 26 0 (netComputed guide 0 22 0) false false g p ≤
      (dot22 w.k (Paired.load p false) true W (pickFrequency 0 g p) +
        dot22 w.k (Paired.load p false) false W (pickFrequency 0 g p)) / 2 := by
  have sz := (possible h hp 0).count
  rw [eb] at sz
  have f : Paired.load p = amounts w.k (Paired.load p false) := by
    funext x
    cases x
    · rfl
    change Paired.load p true = 14-w.k-Paired.load p false
    omega
  have eq : populationSize w.k (amounts w.k (Paired.load p false)) = 14 := by
    rw [←f]
    change w.k+Paired.load p false+Paired.load p true = 14
    omega
  have a := allPanel22 h hp eb ea W fc
  rw [f,billSum22 _ _ _ _ eq] at a
  exact a
#print axioms weightedStay22
end Joint
end LatePair
end Duty
end

section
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
namespace Long
open _root_.Uniform2754.Small.Packed Polynomial
open _root_.RadiusMini.Trial _root_.RadiusMini.Mixed
set_option maxHeartbeats 6500000
set_option maxRecDepth 44000
set_option exponentiation.threshold 1500000

theorem mixedCombine (B s p D y γ : ℕ) :
    _root_.RadiusMini.Mixed.combine B s p D y γ =
    ∑ m : Fin 16, _root_.RadiusMini.Mixed.build B s p D y γ m := by
  unfold _root_.RadiusMini.Mixed.combine jointNucleus
  rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange,sum_mul,sum_mul]
  refine sum_congr rfl fun m _ => ?_
  simp only [_root_.RadiusMini.Mixed.build,nucleus,_root_.RadiusMini.Trial.add,←listSums,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [pow_add]
  ring

theorem fusedToValid (s p D y γ w : ℕ) (hs : s ≤ 14) (hp : p+D+γ ≤ 8)
    (check : fusedValid s p D y γ w) :
    _root_.RadiusMini.Mixed.validate s p D y γ w := by
  let Q := fun m : Fin 16 => hotBasisPoly (22-s-8) D (8-γ-(p-0)-(D-0)) (γ-0-0)
    (laneTickets 22 8 s p D 0 {0} (Bands.Cohorts.ChainRim.masked m)) (hotRank s p y m)
  have ev (m : Fin 16) (B : ℕ) :
      (Q m).eval B = _root_.RadiusMini.Mixed.build B s p D y γ m := by
    exact (hotBasisEval _ _ _ _ _ _ _).trans
      (mixedViaBasis s p D γ 0 0 y hs (by omega) (by omega) (by omega) (by omega) m B)
  have ph (B : ℕ) :
      (∑ m : Fin 16,Q m).eval B = _root_.RadiusMini.Mixed.combine B s p D y γ := by
    rw [eval_finsetSum,mixedCombine]
    exact sum_congr rfl fun m _ => ev m B
  have fit : (∑ m : Fin 16,Q m).eval 1 < _root_.RadiusMini.Trial.base :=
    (ph 1).trans_lt check.1
  have single (m : Fin 16) : (Q m).eval 1 < _root_.RadiusMini.Trial.base := by
    rw [eval_finsetSum] at fit
    exact (single_le_sum (f:=fun m => (Q m).eval 1) (fun _ _ => Nat.zero_le _) (mem_univ m)).trans_lt fit
  constructor
  · intro m
    rw [←ev]
    exact single m
  have one (m : Fin 16) :
      _root_.RadiusMini.Mixed.quoteAt s p D y γ m = (Q m).coeff (22-(s+p)) *
        (2048^(3*22) * _root_.RadiusMini.Trial.mulDown D D) := by
    rw [_root_.RadiusMini.Mixed.quoteAt,←ev,←polynomial_limb _ _ (single m)]
    rfl
  rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  simp only [one,←sum_mul,←finsetSum_coeff,←polynomial_limb _ _ fit,ph]
  exact check.2
#print axioms fusedToValid
end Long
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
open _root_.RadiusMini.Mixed
set_option maxRecDepth 44000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 1500000

def mixedFees : MixedGrid
  | 0, p, D, y, γ => (panel0 p D)[y*(9-p-D)+γ]!
  | 1, p, D, y, γ => (panel1 p D)[y*(9-p-D)+γ]!
  | 2, p, D, y, γ => (panel2 p D)[y*(9-p-D)+γ]!
  | 3, p, D, y, γ => (panel3 p D)[y*(9-p-D)+γ]!
  | 4, p, D, y, γ => (panel4 p D)[y*(9-p-D)+γ]!
  | 5, p, D, y, γ => (panel5 p D)[y*(9-p-D)+γ]!
  | 6, p, D, y, γ => (panel6 p D)[y*(9-p-D)+γ]!
  | 7, p, D, y, γ => (panel7 p D)[y*(9-p-D)+γ]!
  | 8, p, D, y, γ => (panel8 p D)[y*(9-p-D)+γ]!
  | 9, p, D, y, γ => (panel9 p D)[y*(9-p-D)+γ]!
  | 10, p, D, y, γ => (panel10 p D)[y*(9-p-D)+γ]!
  | 11, p, D, y, γ => (panel11 p D)[y*(9-p-D)+γ]!
  | 12, p, D, y, γ => (panel12 p D)[y*(9-p-D)+γ]!
  | 13, p, D, y, γ => (panel13 p D)[y*(9-p-D)+γ]!
  | 14, p, D, y, γ => (panel14 p D)[y*(9-p-D)+γ]!
  | _, _, _, _, _ => 0

theorem verifiedPrices : WeightedPrices mixedFees := by
  intro s hs p hp D hlo hd y hy γ hγ
  refine Long.fusedToValid s p D y γ _ hs (by omega) ?_
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=9 ∨ s=10 ∨ s=11 ∨ s=12 ∨ s=13 ∨ s=14 := by omega
  · exact panel0_ok p hp D hlo hd y hy γ hγ
  · exact panel1_ok p hp D hlo hd y hy γ hγ
  · exact panel2_ok p hp D hlo hd y hy γ hγ
  · exact panel3_ok p hp D hlo hd y hy γ hγ
  · exact panel4_ok p hp D hlo hd y hy γ hγ
  · exact panel5_ok p hp D hlo hd y hy γ hγ
  · exact panel6_ok p hp D hlo hd y hy γ hγ
  · exact panel7_ok p hp D hlo hd y hy γ hγ
  · exact panel8_ok p hp D hlo hd y hy γ hγ
  · exact panel9_ok p hp D hlo hd y hy γ hγ
  · exact panel10_ok p hp D hlo hd y hy γ hγ
  · exact panel11_ok p hp D hlo hd y hy γ hγ
  · exact panel12_ok p hp D hlo hd y hy γ hγ
  · exact panel13_ok p hp D hlo hd y hy γ hγ
  · exact panel14_ok p hp D hlo hd y hy γ hγ

theorem settledProfile {w : Window} {E L : ℕ} {freq : Code → ℕ}
    (ok : Possible 22 0 w E L freq) (eb : mass freq (fun _ => 1) = 8) :
    ValidCell 22 16 0 false false (E+L) freq (blendedQuote mixedFees freq) :=
  weightedProfile ok eb verifiedPrices

#print axioms settledProfile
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
open _root_.RadiusMini.Bias Paired.Duty
set_option maxRecDepth 32000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1500000

def bareFee22 (W : MixedGrid) (s A p t : ℕ) : Channel := fun bit D k =>
  if D ≤ 1 then 0 else
    (W s p D (if bit then t else t-1) (A-t-k) : ℚ) / ((2^320:ℕ):ℚ)

def mixedRaw22 (W : MixedGrid) (freq : Code → ℕ) (s : ℕ) :=
  let A := mass freq (fun c => c.2.2.2)
  max 0 (lookup 8 A freq (bareFee22 W s A))

theorem mixedScale22 (W : MixedGrid) (freq : Code → ℕ) (m : Mask) (t s : ℕ) (hs : s ≤ 14) :
    blendedQuote W freq m t s = multiplier m * (mixedRaw22 W freq s/1000000) := by
  simp only [blendedQuote,if_pos hs,mixedRaw22]
  rw [←mul_div_assoc, mul_div_right_comm, mul_max_of_nonneg _ _ (by positivity),mul_zero]
  apply congrArg (max 0)
  simp only [lookup,dotCost,mul_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun t _ =>
    sum_congr rfl fun D _ => sum_congr rfl fun k _ => ?_
  simp only [blendedPrice,bareFee22,Nat.cast_mul]
  split
  · simp
  push_cast
  ring

def mixedDot22 (k e : ℕ) (v : Bool) (W : MixedGrid) (freq : Code → ℕ) :=
  (∑ s ∈ range 15, (bucket22 k e v s:ℚ) * (mixedRaw22 W freq s/1000000)) / 23120^15

theorem mixedSum22 (k e : ℕ) (v : Bool) (W : MixedGrid) (freq : Code → ℕ)
    (h : populationSize k (amounts k e) = 14) (t : ℕ) :
    (∑ m ∈ Paired.Duty.selected 0 false false,
      Paired.ticketPrice 16 7 k (amounts k e) ∅ v m (blendedQuote W freq m t)) =
        mixedDot22 k e v W freq := by
  have d : commonUnit 7 k (amounts k e) = 23120^15 := by
    unfold commonUnit
    rw [h,show Paths.radix 7=1445 by decide]
    norm_num
  simp only [Paired.unitEq,h,d,←sum_div,mixedDot22]
  rw [sum_comm]
  refine congrArg (fun x : ℚ => x / 23120^15) (sum_congr rfl fun s hs => ?_)
  have hle : s ≤ 14 := Nat.le_of_lt_succ (mem_range.mp hs)
  rw [←bucket22_eq _ _ _ h _ hle,Nat.cast_sum,sum_mul]
  refine sum_congr rfl fun m _ => ?_
  rw [mixedScale22 _ _ _ _ _ hle,Nat.cast_mul,mul_assoc]

theorem mixedBill22 (k e : ℕ) (W : MixedGrid) (freq : Code → ℕ)
    (h : populationSize k (amounts k e) = 14) :
    billEnd 16 k (amounts k e) 0 false false (blendedQuote W freq) =
      (mixedDot22 k e true W freq + mixedDot22 k e false W freq) / 2 := by
  simp only [billEnd,noDue22,endTicket,Paired.resolve,Finset.not_nonempty_empty,if_false,
    sum_add_distrib,←sum_div,sum_sub_distrib,mixedSum22 k e _ W freq h]
  ring

theorem weightedMixed22 {w : Window} {g : Fin 22 → Status} {p : Paired.Pick (Fin 22)}
    (h : Tagged 7 g w) (hp : Paired.weight g 16 7 p ≠ 0)
    (eb : mass (pickFrequency 0 g p) (fun _ => 1) = 8)
    (W : MixedGrid) (fc : WeightedPrices W) :
    terminalPanel 16 26 0 (netComputed guide 0 22 0) false false g p ≤
      (mixedDot22 w.k (Paired.load p false) true W (pickFrequency 0 g p) +
        mixedDot22 w.k (Paired.load p false) false W (pickFrequency 0 g p)) / 2 := by
  have sz := (possible h hp 0).count
  rw [eb] at sz
  have f : Paired.load p = amounts w.k (Paired.load p false) := by
    funext x
    cases x
    · rfl
    change Paired.load p true = 14-w.k-Paired.load p false
    omega
  have eq : populationSize w.k (amounts w.k (Paired.load p false)) = 14 := by
    rw [←f]
    change w.k+Paired.load p false+Paired.load p true = 14
    omega
  have a := panelByCell (i:=0) (d:=0) (incoming:=false) (first:=false) (by decide) h hp
    (weightedProfile (LatePair.possible h hp 0) eb fc)
  rw [show Event.width 0 = 16 by rfl,f,mixedBill22 _ _ _ _ eq] at a
  exact a
#print axioms weightedMixed22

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
open _root_.Uniform2754.Small.Packed
set_option maxRecDepth 32000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1500000

def laneWord (cs : List Group) (age m D : ℕ) :=
  limb (2^128) (jointPack (29-age) (2^128) (cs.map (setLane 1))) (29*D+m)

abbrev OwnerFee := ℕ → ℕ → Bool → ℕ → ℕ → ℕ

def ownerPrice (b A : ℕ) (freq : Code → ℕ) (F : OwnerFee) :=
  ∑ p ∈ range (min 25 b+1), ∑ t ∈ admissibleAges b A p,
    ∑ D ∈ range (b-p+1), ∑ k ∈ range (D+1),
      let a := laneWord (coldGroups freq) 0 (p-t) (D-k)
      let h := laneWord (hotGroups freq) 1 t k
      let c := laneWord (quietGroups freq) 1 t k
      a*((h-c)*F p t false D k + c*F p t true D k)

theorem ownerPriceBound (b A : ℕ) (freq : Code → ℕ) (F : OwnerFee) (R : ℕ)
    (Y : ℕ → ℕ → Channel) (eq : ∀ p t bit D k, Y p t bit D k = (F p t bit D k : ℚ)/R) :
    max 0 (lookup b A freq Y) ≤ (ownerPrice b A freq F:ℚ)/R := by
  apply max_le (by positivity)
  simp only [lookup,dotCost,ownerPrice,Nat.cast_sum,sum_div]
  refine sum_le_sum fun p _ => sum_le_sum fun t _ =>
    sum_le_sum fun D _ => sum_le_sum fun k _ => ?_
  let a := laneWord (coldGroups freq) 0 (p-t) (D-k)
  let h := laneWord (hotGroups freq) 1 t k
  let c := laneWord (quietGroups freq) 1 t k
  have sub : (h:ℚ)-c ≤ ((h-c:ℕ):ℚ) := by
    by_cases hc : c ≤ h
    · rw [Nat.cast_sub hc]
    exact (sub_nonpos.mpr (Nat.cast_le.mpr (le_of_not_ge hc))).trans (Nat.cast_nonneg _)
  simp only [eq,lots,Bool.false_eq_true,if_false,if_true]
  change (a:ℚ)*((h:ℚ)-c)*_ + (a:ℚ)*c*_ ≤ _
  refine (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sub (Nat.cast_nonneg a)) (by positivity)) le_rfl).trans ?_
  simp only [Nat.cast_mul,Nat.cast_add]
  unfold a c h
  apply le_of_eq
  ring

def rawWord22 (W : MixedGrid) (s A : ℕ) : OwnerFee :=
  fun p t bit D k => if D ≤ 1 then 0 else W s p D (if bit then t else t-1) (A-t-k)
def ownerQuote22 (W : MixedGrid) (freq : Code → ℕ) (s : ℕ) :=
  let A := mass freq (fun c => c.2.2.2)
  ownerPrice 8 A freq (rawWord22 W s A)
theorem mixedOwner22 (W : MixedGrid) (freq : Code → ℕ) (s : ℕ) :
    mixedRaw22 W freq s ≤ (ownerQuote22 W freq s:ℚ)/((2^320:ℕ):ℚ) := by
  refine ownerPriceBound _ _ _ _ _ _ ?_
  intro p t bit D k
  simp only [bareFee22,rawWord22]
  split <;> simp
#print axioms mixedOwner22
end Joint
namespace Joint
open _root_.RadiusMini.Bias Paired.Duty
set_option maxRecDepth 32000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1500000

def payOwner22 (k e : ℕ) (v : Bool) (W : MixedGrid) (freq : Code → ℕ) :=
  ∑ s ∈ range 15, bucket22 k e v s * ownerQuote22 W freq s
def payUnit22 : ℕ := 2^320*1000000*23120^15

theorem mixedCharge22 (k e : ℕ) (v : Bool) (W : MixedGrid) (freq : Code → ℕ) :
    mixedDot22 k e v W freq ≤ (payOwner22 k e v W freq:ℚ)/payUnit22 := by
  simp only [mixedDot22,payOwner22,Nat.cast_sum,sum_div]
  refine sum_le_sum fun s _ => ?_
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mixedOwner22 W freq s) (by norm_num)) (Nat.cast_nonneg _))
        (by positivity)).trans ?_
  unfold payUnit22
  push_cast
  apply le_of_eq
  ring

def closedOwner22 (k e : ℕ) (freq : Code → ℕ) :=
  payOwner22 k e true mixedFees freq + payOwner22 k e false mixedFees freq

theorem mixedBound22 {w : Window} {g : Fin 22 → Status} {p : Paired.Pick (Fin 22)}
    (h : Tagged 7 g w) (hp : Paired.weight g 16 7 p ≠ 0)
    (eb : mass (pickFrequency 0 g p) (fun _ => 1) = 8) :
    terminalPanel 16 26 0 (netComputed guide 0 22 0) false false g p ≤
      (closedOwner22 w.k (Paired.load p false) (pickFrequency 0 g p):ℚ) / ((2*payUnit22:ℕ):ℚ) := by
  refine (weightedMixed22 h hp eb mixedFees verifiedPrices).trans ?_
  refine (div_le_div_of_nonneg_right
    (add_le_add (mixedCharge22 _ _ _ _ _) (mixedCharge22 _ _ _ _ _)) (by norm_num)).trans ?_
  unfold closedOwner22
  push_cast
  apply le_of_eq
  ring
#print axioms mixedBound22
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
