import Uniform2754ChainRadiusProofRank
import Uniform2754OrdinaryHistoryProbePickAdjDot
import Alias29Radix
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

open Signed

def linearPair (v : Status) (u b : ℕ) (W : Run → ℚ) : ℚ × ℚ :=
  (∑ r ∈ (Paired.menu v u b).toFinset, if Cohorts.still v r then 0 else W r,
   ∑ r ∈ (Paired.menu v u b).toFinset, if Cohorts.still v r then W r else 0)

def linearTerm (a : ℚ × ℚ) := C8 a.1 + C8 a.2 * tagD8

theorem term_eq (v : Status) (u b : ℕ) (W : Run → ℚ) :
    linearTerm (linearPair v u b W) = Cohorts.line v u b W := by
  simp only [linearTerm,linearPair,map_sum,sum_mul,←sum_add_distrib,Cohorts.line]
  refine sum_congr rfl fun r _ => ?_
  split <;> simp

def series (L : List (ℚ × ℚ)) := (L.map linearTerm).prod

theorem seriesMix (L : List (ℚ × ℚ)) (F : ℕ → ℚ) (x : ℚ) (j : ℕ) :
    evaluateLine F (C8 x * tagD8^j * series L) = x * mix L F j := by
  induction L generalizing x j with
  | nil => simp [series,Signed.mix,oneEvaluate]
  | cons a L ih =>
    have e : C8 x * tagD8^j * series (a::L) =
        C8 (x*a.1) * tagD8^j * series L + C8 (x*a.2) * tagD8^(j+1) * series L := by
      rw [show series (a::L) = linearTerm a * series L by simp [series],linearTerm,
        map_mul,map_mul,pow_succ]
      ring
    rw [e,map_add,ih,ih,Signed.mix]
    ring

theorem seriesCoeff (L : List (ℚ × ℚ)) (j : ℕ) :
    evaluateLine (fun i => if i=j then 1 else 0) (series L) = Assignment.coeff L j := by
  have e := seriesMix L (fun i => if i=j then 1 else 0) 1 0
  simp only [map_one,pow_zero,one_mul,mixDot,dot,zero_add,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_range] at e
  rw [e]
  split
  · rfl
  · exact (vanished _ _ (by omega)).symm

def rankFactors (u : ℕ) (a : Fin (radix (8 : Fin 11).val)) (x : Masks.Mask)
    (k total young : ℕ) :=
  List.replicate k (linearPair .centered u 8 (lineWeight .centered False False 1 8 a x)) ++
  List.replicate (total-young) (linearPair .pending u 8 (lineWeight .pending True False 1 8 a x)) ++
  List.replicate young (linearPair .pending u 8 (lineWeight .pending True True 1 8 a x))

theorem rankFactorsEq (u : ℕ) (a : Fin (radix (8 : Fin 11).val)) (x : Masks.Mask)
    (k total young : ℕ) :
    series (rankFactors u a x k total young) = powers u 8 1 a x k total young := by
  simp only [series,rankFactors,List.map_append,List.map_replicate,List.prod_append,
    List.prod_replicate,term_eq]
  rfl

theorem rankPriceExact (u : ℕ) (v : Mask) (k total young j : ℕ) :
    rankPrice u v k total young j =
      avg (fun a => ∑ x : Masks.Mask,orientation v x *
        Assignment.coeff (rankFactors u a x k total young) j) := by
  unfold rankPrice evalPowers
  simp_rw [←rankFactorsEq,seriesCoeff]

#print axioms rankPriceExact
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

namespace RankPacking
open _root_.Alias29.Radix
abbrev Factors := List (ℕ × ℕ)
def value (b : ℕ) (L : Factors) := (L.map fun a => a.1+a.2*b).prod
def digits : Factors → ℕ → ℕ
  | [], i => if i=0 then 1 else 0
  | a::L, i => a.1 * digits L i + if i=0 then 0 else a.2 * digits L (i-1)

theorem beyond (L : Factors) (i : ℕ) (big : L.length < i) : digits L i = 0 := by
  induction L generalizing i with
  | nil => simp [digits,show i ≠ 0 by simpa using big.ne']
  | cons a L ih =>
    rw [List.length_cons] at big
    rw [digits,if_neg (by omega : i≠0),ih _ (by omega),ih _ (by omega)]
    ring

theorem value_eq (b : ℕ) (L : Factors) : value b L = _root_.Alias29.Radix.encode b (L.length+1) (digits L) := by
  induction L with
  | nil => simp [value,_root_.Alias29.Radix.encode,digits]
  | cons a L ih =>
    rw [show value b (a::L) = (a.1+a.2*b)*value b L by simp [value],ih,List.length_cons,add_mul]
    unfold _root_.Alias29.Radix.encode
    simp only [digits,add_mul,sum_add_distrib]
    congr 1
    · conv_rhs => rw [sum_range_succ]
      rw [beyond L (L.length+1) (by omega),mul_zero,zero_mul,add_zero,mul_sum]
      exact sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
    conv_rhs => rw [sum_range_succ']
    rw [if_pos rfl,zero_mul,add_zero,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel,pow_succ]
    ring

theorem unpack_eq (b : ℕ) (L : Factors) (small : value 1 L < b) (j : ℕ) (hj : j ≤ L.length) :
    _root_.Alias29.Radix.unpack b (value b L) j = digits L j := by
  rw [value_eq]
  apply _root_.Alias29.Radix.extract b (by omega) _ _ _ _ (by omega)
  intro i hi
  apply lt_of_le_of_lt _ small
  rw [value_eq,_root_.Alias29.Radix.encode]
  simp only [one_pow,mul_one]
  exact single_le_sum (f:=digits L) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)

def scaled (d : ℕ) (a : ℕ × ℕ) : ℚ × ℚ := (a.1/(d:ℚ),a.2/(d:ℚ))

theorem scaled_eq (d : ℕ) (L : Factors) (j : ℕ) :
    Assignment.coeff (L.map (scaled d)) j = digits L j / (d:ℚ)^L.length := by
  induction L generalizing j with
  | nil => simp [Assignment.coeff,digits]
  | cons a L ih =>
    rw [List.map_cons,Assignment.coeff,digits,ih,List.length_cons,pow_succ']
    simp only [scaled,Nat.cast_add,Nat.cast_mul]
    split <;> simp [ih,div_mul_div_comm,←add_div]

#print axioms scaled_eq
#print axioms unpack_eq
end RankPacking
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

namespace RankPacking
open _root_.Alias29.Radix
variable {A : Type} [Fintype A]

def aggregate (b : ℕ) (L : A → Factors) := ∑ a,value b (L a)

theorem aggregate_eq (b l : ℕ) (L : A → Factors) (len : ∀ a,(L a).length=l) :
    aggregate b L = _root_.Alias29.Radix.encode b (l+1) (fun i => ∑ a,digits (L a) i) := by
  unfold aggregate
  simp_rw [value_eq,len,_root_.Alias29.Radix.encode,sum_mul]
  rw [sum_comm]

def read (b z l j : ℕ) :=
  if j ≤ l then _root_.Alias29.Radix.unpack b z j else 0

theorem read_eq (b l : ℕ) (L : A → Factors) (len : ∀ a,(L a).length=l)
    (small : aggregate 1 L < b) (j : ℕ) :
    read b (aggregate b L) l j = ∑ a,digits (L a) j := by
  rw [read,aggregate_eq b l L len]
  split
  · apply _root_.Alias29.Radix.extract b (by omega) _ _ _ _ (by omega)
    intro i hi
    apply lt_of_le_of_lt _ small
    rw [aggregate_eq 1 l L len,_root_.Alias29.Radix.encode]
    simp only [one_pow,mul_one]
    exact single_le_sum (f:=fun j => ∑ a,digits (L a) j) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
  · symm
    apply sum_eq_zero
    intro a _
    apply beyond
    rw [len];omega

abbrev Target := Fin (radix (8 : Fin 11).val)
theorem aggregateRank (u k total young b D : ℕ) (L : Masks.Mask → Target → Factors)
    (eq : ∀ x a,rankFactors u a x k total young = (L x a).map (scaled D))
    (safe : ∀ x,aggregate 1 (L x) < b) (v : Mask) (j : ℕ) :
    rankPrice u v k total young j =
      (∑ x : Masks.Mask,orientation v x *
        ((read b (aggregate b (L x)) (k+(total-young)+young) j : ℚ) /
          (D:ℚ)^(k+(total-young)+young))) / Fintype.card Target := by
  have len (x : Masks.Mask) (a : Target) : (L x a).length=k+(total-young)+young := by
    simpa only [rankFactors,List.length_append,List.length_replicate,List.length_map]
      using congrArg List.length (eq x a).symm
  rw [rankPriceExact,avg,sum_comm]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [read_eq _ _ _ (len x) (safe x),Nat.cast_sum,sum_div,mul_sum]
  exact sum_congr rfl fun a _ => by rw [eq,scaled_eq,len]

#print axioms aggregateRank
end RankPacking
end Duty
end

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace RankPacking
open _root_.Alias29.Radix
def rankDen := 65536 * Fintype.card Target
def copies (v : Status) (z : Run) : ℕ :=
  if z=.dark then 65536 else (if v.live then 4096 else 1) * (z.atom 1).copies

def below (a : Target) (x : Masks.Mask) (z : Run) : ℕ :=
  ∑ i : Target, if Paths.offerAt 8 (z.atom 1) i ≤ testRank 8 a x then 1 else 0

def atomPrice (v : Status) (A D : Prop) (a : Target) (x : Masks.Mask) (z : Run) :=
  if Cohorts.gate v A D z then copies v z * below a x z else 0

theorem below_eq (a : Target) (x : Masks.Mask) (z : Run) :
    tested 8 a x z = (below a x z:ℚ)/Fintype.card Target := by
  unfold tested avg below Masks.ind
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rfl

theorem atom_eq (v : Status) (A D : Prop) (a : Target) (x : Masks.Mask) (z : Run) :
    lineWeight v A D 1 8 a x z = (atomPrice v A D a x z:ℚ)/rankDen := by
  have eq : Cohorts.unitFee v z = (copies v z:ℚ)/65536 := by
    unfold Cohorts.unitFee copies
    split_ifs <;> push_cast <;> ring
  rw [lineWeight,eq,below_eq,atomPrice,rankDen,Masks.ind]
  split <;> simp only [ite_self,mul_one,one_mul,zero_mul,Nat.cast_zero,zero_div,Nat.cast_mul,
    Nat.cast_ofNat,div_mul_div_comm]

def rawPair (v : Status) (u : ℕ) (A D : Prop) (a : Target) (x : Masks.Mask) : ℕ × ℕ :=
  (∑ z ∈ (Paired.menu v u 8).toFinset, if Cohorts.still v z then 0 else atomPrice v A D a x z,
   ∑ z ∈ (Paired.menu v u 8).toFinset, if Cohorts.still v z then atomPrice v A D a x z else 0)

theorem pair_eq (v : Status) (u : ℕ) (A D : Prop) (a : Target) (x : Masks.Mask) :
    linearPair v u 8 (lineWeight v A D 1 8 a x) = scaled rankDen (rawPair v u A D a x) := by
  simp only [linearPair,scaled,rawPair,Nat.cast_sum,sum_div,atom_eq]
  congr 1 <;> refine sum_congr rfl fun i _ => ?_ <;> split <;> simp

def raw (u k total young : ℕ) (x : Masks.Mask) (a : Target) : Factors :=
  List.replicate k (rawPair .centered u False False a x) ++
  List.replicate (total-young) (rawPair .pending u True False a x) ++
  List.replicate young (rawPair .pending u True True a x)

theorem raw_eq (u k total young : ℕ) (x : Masks.Mask) (a : Target) :
    rankFactors u a x k total young = (raw u k total young x a).map (scaled rankDen) := by
  simp only [raw,rankFactors,List.map_append,List.map_replicate,pair_eq]

def base (u k total young : ℕ) := (∑ x : Masks.Mask,aggregate 1 (raw u k total young x)) + 1

theorem exactRaw (u k total young : ℕ) (v : Mask) (j : ℕ) :
    let b := base u k total young
    rankPrice u v k total young j =
      (∑ x : Masks.Mask,orientation v x *
        ((read b (aggregate b (raw u k total young x)) (k+(total-young)+young) j : ℚ) /
          (rankDen:ℚ)^(k+(total-young)+young))) / Fintype.card Target := by
  apply aggregateRank _ _ _ _ _ _ _ (raw_eq u k total young)
  intro x
  apply Nat.lt_succ_of_le
  exact single_le_sum (f:=fun y => aggregate 1 (raw u k total young y)) (fun _ _ => Nat.zero_le _) (mem_univ x)

#print axioms exactRaw
end RankPacking
end Duty
end

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace RankPacking
open _root_.Alias29.Radix
def sign (v : Mask) (x : Masks.Mask) : ℤ :=
  ∏ i : Fin 4, if i ∈ v then if x i then 1 else 0 else if x i then -1 else 1

theorem sign_eq (v : Mask) (x : Masks.Mask) : (sign v x:ℚ) = orientation v x := by
  unfold sign orientation polarity
  rw [Int.cast_prod]
  exact prod_congr rfl fun i _ => by split_ifs <;> norm_num

def polynomial (b : ℕ) (z : ℕ × ℕ) := z.1+z.2*b

def batch (u k total young b : ℕ) (x : Masks.Mask) :=
  ∑ a : Target,
    polynomial b (rawPair .centered u False False a x)^k *
    polynomial b (rawPair .pending u True False a x)^(total-young) *
    polynomial b (rawPair .pending u True True a x)^young

theorem batch_eq (u k total young b : ℕ) (x : Masks.Mask) :
    batch u k total young b x = aggregate b (raw u k total young x) := by
  simp only [batch,aggregate,raw,value,polynomial,List.map_append,List.prod_append,
    List.map_replicate,List.prod_replicate]

def numerator (u k total young b : ℕ) (v : Mask) (j : ℕ) : ℤ :=
  ∑ x : Masks.Mask,sign v x * (read b (batch u k total young b x) (k+(total-young)+young) j : ℤ)

def denominator (k total young : ℕ) := rankDen^(k+(total-young)+young) * Fintype.card Target

theorem price_eq (u k total young b : ℕ) (v : Mask) (j : ℕ)
    (safe : ∀ x,batch u k total young 1 x < b) :
    rankPrice u v k total young j =
      (numerator u k total young b v j:ℚ) / denominator k total young := by
  simp_rw [batch_eq] at safe
  rw [aggregateRank u k total young b rankDen _ (raw_eq u k total young) safe, numerator,denominator,
      Int.cast_sum,Nat.cast_mul,Nat.cast_pow,←div_div]
  simp only [Int.cast_mul,sign_eq,Int.cast_natCast,batch_eq,←mul_div_assoc,←sum_div]

theorem payRank (u k total young b : ℕ) (v : Mask) (j scale price : ℕ)
    (safe : ∀ x,batch u k total young 1 x < b)
    (ok : numerator u k total young b v j * scale ≤ (price:ℤ) * denominator k total young) :
    rankPrice u v k total young j * scale ≤ (price:ℚ) := by
  have pos : 0 < denominator k total young := by
    unfold denominator rankDen
    have : 0 < Fintype.card Target := by rw [Fintype.card_fin];decide
    positivity
  rw [price_eq _ _ _ _ _ _ _ safe,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact_mod_cast ok

#print axioms payRank
end RankPacking
end Duty
end

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace RankPacking
open _root_.Alias29.Radix
open _root_.Alias29.CDF

def lookupCount (t : _root_.Alias29.CDF.Quad) (z : Run) :=
  if Paths.visits 8 (z.atom 1) t then Paths.countAt (Paths.packed 8) (restrictTo 8 (z.atom 1) t) else 0

theorem lookup_eq (a : Target) (x : Masks.Mask) (z : Run) :
    below a x z = lookupCount (testRank 8 a x) z := by
  have ht (i : Fin 4) : testRank 8 a x i ≤ Paths.cap 8+1 := by
    unfold testRank
    split
    · exact (Paths.bounded 8 a _).trans (Nat.le_succ _)
    exact le_rfl
  rw [lookupCount,countedSends _ _ _ ht,below]
  by_cases h : Paths.visits 8 (z.atom 1) (testRank 8 a x)
  · simp only [offerIff,h,true_and,if_true,←sum_filter,sum_const,smul_eq_mul,mul_one]
    congr 1
  · simp [offerIff,h]

def fromGrid (v : Status) (A D : Prop) (t : _root_.Alias29.CDF.Quad) (z : Run) :=
  if Cohorts.gate v A D z then copies v z * lookupCount t z else 0

def gridPair (v : Status) (A D : Prop) (t : _root_.Alias29.CDF.Quad) : ℕ × ℕ :=
  (∑ z ∈ (Paired.menu v 0 8).toFinset, if Cohorts.still v z then 0 else fromGrid v A D t z,
   ∑ z ∈ (Paired.menu v 0 8).toFinset, if Cohorts.still v z then fromGrid v A D t z else 0)

theorem raw_grid (v : Status) (u : ℕ) (A D : Prop) (a : Target) (x : Masks.Mask) :
    rawPair v u A D a x = gridPair v A D (testRank 8 a x) := by
  have same : Paired.menu v u 8 = Paired.menu v 0 8 := by
    simp [Paired.menu,Reentry.starts]
  simp only [rawPair,gridPair,same,atomPrice,fromGrid,lookup_eq]

theorem widths (u w k total young : ℕ) (v : Mask) (j : ℕ) :
    rankPrice u v k total young j = rankPrice w v k total young j := by
  rw [exactRaw u,exactRaw w]
  have e : raw u k total young = raw w k total young := by
    funext x a
    simp only [raw,raw_grid]
  simp only [base,e]

abbrev Shape := (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)
def shapeAt (x : Masks.Mask) (a : Target) : Shape :=
  let t := testRank 8 a x
  (gridPair .centered False False t,gridPair .pending True False t,gridPair .pending True True t)

def atShape (k total young b : ℕ) (s : Shape) :=
  polynomial b s.1 ^ k * polynomial b s.2.1 ^ (total-young) * polynomial b s.2.2 ^ young

def frequency (x : Masks.Mask) (s : Shape) := (univ.filter (fun a => shapeAt x a = s)).card

theorem collapseBatch (u k total young b : ℕ) (x : Masks.Mask) (S : Finset Shape)
    (cover : ∀ a,shapeAt x a ∈ S) :
    batch u k total young b x = ∑ s ∈ S, frequency x s * atShape k total young b s := by
  rw [batch,←sum_fiberwise_of_maps_to (fun a _ => cover a :
      ∀ a ∈ univ, shapeAt x a ∈ S)]
  refine sum_congr rfl fun s _ => ?_
  rw [frequency,←smul_eq_mul,←sum_const]
  refine sum_congr rfl fun a ha => ?_
  rw [←(mem_filter.mp ha).2]
  simp only [raw_grid,atShape,shapeAt]

#print axioms collapseBatch
#print axioms widths
end RankPacking
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
