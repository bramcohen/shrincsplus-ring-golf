import Uniform2754ChainRadiusProofPilot
import Uniform2754ChainRadiusProofCDF
import Alias29ContactsPairRankLiteEq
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

namespace PairMenu
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

variable (c : Context) (com : c.common = 2) (load : c.load = 3)

def atCard (far : Bool) (tags : List ℕ) := PackedRow.finalPrice c 0 far tags [] []

include com in
theorem cut (far : Bool) (tags : List ℕ)
    (big : (if far then 1 else 2) < tags.length) : atCard c far tags = 0 := by
  have bound : c.common < (input 0 far tags []).length := by
    cases far <;> simp [com,input] at * <;> omega
  unfold atCard PackedRow.finalPrice listPrice
  dsimp only
  split
  · unfold ChainRim.evaluate
    exact sum_eq_zero fun s _ => sum_eq_zero fun r _ =>
      if_neg (fun h => Nat.not_le_of_lt bound h.1)
  rfl

theorem skipFirst : Sparse.empty (rule 3 0) 520 126 500 2 = true := by decide +kernel
theorem skipSecond : Sparse.empty (rule 3 0) 520 126 246 1 = true := by decide +kernel
theorem first : rule 3 0 254 500 = .split 2 := by
  have h : opcode 3 0 254 500 = 2 := by decide +kernel
  simp [rule,h]
theorem second : rule 3 0 254 246 = .split 1 := by
  have h : opcode 3 0 254 246 = 2 := by decide +kernel
  simp [rule,h]

theorem menus :
    PackedRow.run c 3 1 0 (fun _ => 0) 0 {0} ∅ (program 3 0) =
    scList (rule 3 0) 521 254 500 (atCard c false) +
    scList (rule 3 0) 521 254 246 (atCard c true) := by
  unfold PackedRow.run
  have a : Ordinary2754.Second.need 3 (Ordinary2754.cap 3) (28+(0:Fin 4).val+1) 512 = 500 := by decide +kernel
  have b : 256-Wave.window 3 (Ordinary2754.cap 3) (36-(28+(0:Fin 4).val+1)) 256-3*2 = 246 := by decide +kernel
  have one (far : Bool) : PackedRow.oneMask c 3 (Ordinary2754.cap 3) 1 (fun _ => 0) 0 {0} ∅ (program 3 0) far = atCard c far := by
    funext tags
    simp [PackedRow.oneMask,earlySlots,Witness.suffix,stackList,PackedRow.fine,History2754.firstLoss,atCard]
  simp only [a,b,one,Nat.sub_zero]
  rfl


include com in
theorem shrink :
    PackedRow.run c 3 1 0 (fun _ => 0) 0 {0} ∅ (program 3 0) =
    atCard c false [254,254] / 2 + atCard c true [254] := by
  have a := Sparse.skip skipFirst (g:=fun d => atCard c false (List.replicate 0 254 ++ d))
    (fun l h => cut c com _ _ (by simpa using h))
  have b := Sparse.skip skipSecond (g:=fun d => atCard c false (List.replicate 1 254 ++ d))
    (fun l h => cut c com _ _ (by simp;omega))
  have z := Sparse.skip skipSecond (g:=fun d => atCard c true (List.replicate 0 254 ++ d))
    (fun l h => cut c com _ _ (by simpa using h))
  rw [menus c]
  conv_lhs =>
    lhs; rw [scList]
  conv_lhs =>
    rhs; rw [scList]
  have lower : History2754.lower 254 = 126 := by decide +kernel
  norm_num [first,second,sum_range_succ,lower,Nat.factorial,List.replicate_succ] at a b z ⊢
  rw [a,b,z]
  ring

def two (fees : List (Bool → ℚ)) :=
  rowEval 2 0 0 c.extra 0 c.blocks (fun k => sleepers (c.dark-2) (c.recent-k)) c.active
    (Assignment.coeff (fees.map (padded (earlyK 3 2 0))))
    (duplex [] 0)

include com load in
theorem two_eq (far : Bool) (tags : List ℕ) (h : (input 0 far tags []).length = 2) :
    atCard c far tags = two c (input 0 far tags []) := by
  unfold atCard PackedRow.finalPrice listPrice
  dsimp only [List.reverse_nil]
  have ok : availableCards [] := by simp [availableCards]
  simp only [ok,and_self,if_true,h,ChainRim.evaluate,com,load,List.length_nil,finalRates]
  rw [sum_range_one,sum_range_succ,sum_range_succ,sum_range_one]
  simp [Assignment.feasible,two]


def compact := two c (input 0 false [254,254] []) / 2 + two c (input 0 true [254] [])

include com load in
theorem compact_eq :
    PackedRow.run c 3 1 0 (fun _ => 0) 0 {0} ∅ (program 3 0) = compact c := by
  rw [shrink c com,two_eq c com load false _ (by rfl),two_eq c com load true _ (by rfl)]
  rfl

#print axioms compact_eq
end PairMenu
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
open _root_.Alias29.CDF

theorem rootGrid (t : _root_.Alias29.CDF.Quad) (R : ℕ) (ht : ∀ i,t i ≤ Paths.cap 8 + 1) :
    polynomial R (gridPair .centered False False t) = 4096 * centerDigits 8 t R := by
  rw [←centerDigitsEq 8 t R 0 false ht]
  have menu : Paired.menu .centered 0 8 =
      [.initial 0,.initial 1,.initial 2,.initial 3,.initial 4] := rfl
  have g (j : ℕ) : Cohorts.gate .centered False False (.initial j) := by
    simp [Cohorts.gate,Status.live]
  have e (j : ℕ) : fromGrid .centered False False t (.initial j) =
      4096 * ((Run.initial j).atom 1).copies * oneCount 8 (.plain (.initial j)) t := by
    rw [fromGrid,if_pos (g j),copies]
    rfl
  simp only [gridPair,polynomial,booth,Paired.offers,menu,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,List.toFinset_cons,List.toFinset_nil]
  simp [e,sliceNum,rawNum,Paired.band,Status.live,Choice.shape,Choice.radius,
    Run.wide,Cohorts.still,Run.atSlot,Event.live,stayNum]
  ring

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 31000 in
set_option exponentiation.threshold 300000 in
theorem rawZero :
    _root_.Alias29.PairLite.calcSum 0 8 1 (fun _ => 0) true 0 (fun _ => false) (fun _ => false)
      = 5496032 := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 31000 in
set_option exponentiation.threshold 300000 in
theorem rawOne :
    _root_.Alias29.PairLite.calcSum 0 8 1 (fun _ => 0) true 1 (fun _ => false) (fun _ => false)
      = 5705552 := by decide +kernel

#print axioms rawZero
#print axioms rootGrid
end RankPacking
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
open _root_.Alias29.CDF

theorem rootLinear (u R : ℕ) (a : Target) (x : Masks.Mask) :
    let L := rankFactors u a x 1 0 0
    Assignment.coeff L 0 + (R:ℚ)*Assignment.coeff L 1 =
      (codeTerm 0 8 1 (fun _ => 0) ∅ true (testRank 8 a x) R:ℚ) * (4096 / (16*rankDen:ℚ)) := by
  have ht := testBound 8 a x
  have e : codeTerm 0 8 1 (fun _ => 0) ∅ true (testRank 8 a x) R =
      centerDigits 8 (testRank 8 a x) R * 16 := by
    rw [manualEq _ _ _ _ _ _ _ _ ht]
    simp [manualTerm,masksEquiv,roleCount,ask]
  have line (p : ℕ × ℕ) :
      Assignment.coeff [scaled rankDen p] 0 + (R:ℚ)*Assignment.coeff [scaled rankDen p] 1 =
        (polynomial R p : ℚ)/rankDen := by
    simp [Assignment.coeff,scaled,polynomial]
    ring
  dsimp only
  rw [raw_eq,raw]
  simp only [Nat.sub_zero,List.replicate_zero,List.append_nil,List.replicate_one,List.map_cons,List.map_nil,
    raw_grid,line,rootGrid _ _ ht,e,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem rootEq (u R : ℕ) (v : Mask) :
    rankPrice u v 1 0 0 0 + (R:ℚ)*rankPrice u v 1 0 0 1 =
      (_root_.Alias29.PairLite.calcSum 0 8 1 (fun _ => 0) true R (masksEquiv ∅) (masksEquiv v) : ℚ) *
        (4096 / (16*rankDen:ℚ)) / Fintype.card Target := by
  rw [RapidRank.sumLite,←rankEvalEq]
  rw [rankPriceExact,rankPriceExact,avg,avg,←mul_div_assoc,←add_div]
  apply congrArg (fun z : ℚ => z / Fintype.card Target)
  simp only [integralCode,Int.cast_sum,Int.cast_mul,Int.cast_natCast,
    intEq,mul_sum,sum_mul,←sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  refine sum_congr rfl fun x _ => ?_
  rw [mul_left_comm (R:ℚ),←mul_add]
  have h := rootLinear u R a x
  dsimp only at h
  rw [h,mul_assoc]
#print axioms rootEq
end RankPacking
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

namespace PairMenu
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

abbrev Blocks := List Assignment.Block
def occupancy (cs : Blocks) := (cs.map Assignment.Block.n).sum
def ages (cs : Blocks) := (cs.map fun c => c.n * c.recent).sum
def factor (cs : Blocks) := (cs.map fun c => c.u ^ c.n).prod

theorem noRoom (cs : Blocks) (F : ℕ → ℕ → ℚ)
    (off : ∀ i ≤ occupancy cs, ∀ j, F i j = 0) : Assignment.aggregate cs F = 0 := by
  induction cs generalizing F with
  | nil => exact off 0 (Nat.zero_le _) 0
  | cons c cs ih =>
    rw [Assignment.aggregate,Assignment.category]
    apply sum_eq_zero
    intro i hi
    have ok := Nat.le_of_lt_succ (mem_range.mp hi)
    have e : Assignment.aggregate cs (fun k l => F (i+k) (i*c.recent+l)) = 0 :=
      ih _ (fun k hk l => off _ (by simpa [occupancy] using Nat.add_le_add ok hk) _)
    rw [e,mul_zero,mul_zero]

theorem exactFull (cs : Blocks) (F : ℕ → ℕ → ℚ)
    (off : ∀ i < occupancy cs, ∀ j, F i j = 0) :
    Assignment.aggregate cs F = factor cs * F (occupancy cs) (ages cs) := by
  induction cs generalizing F with
  | nil => simp [Assignment.aggregate,factor,occupancy,ages]
  | cons c cs ih =>
    rw [Assignment.aggregate,Assignment.category,sum_eq_single_of_mem c.n
      (mem_range.mpr (Nat.lt_succ_self _))]
    · rw [ih _ (fun k hk l => off _ (by simpa [occupancy] using Nat.add_lt_add_left hk c.n) _)]
      simp [Nat.choose_self,factor,occupancy,ages,mul_assoc]
    intro i hi ne
    have ok := lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hi)) ne
    have e : Assignment.aggregate cs (fun k l => F (i+k) (i*c.recent+l)) = 0 :=
      noRoom _ _ (fun k hk l => off _ (by simpa [occupancy] using Nat.add_lt_add_of_lt_of_le ok hk) _)
    rw [e,mul_zero,mul_zero]

def unitPair (c dark recent : ℕ) (fees : List (Bool → ℚ)) :=
  ∑ h ∈ range 3, Assignment.coeff (fees.map (padded (earlyK 3 2 0))) h *
      (2 * Assignment.dot 0 (duplex [] 0) (Signed.mix (sleepers (dark-2) recent)
        (ChainRim.price c)) h)

theorem factorPair (c : Context) (h : occupancy c.blocks = 2) (fees : List (Bool → ℚ)) :
    two c fees = factor c.blocks * unitPair c.active c.dark (c.recent-ages c.blocks) fees := by
  unfold two rowEval unitPair
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [exactFull c.blocks _ (by intro a ha k; rw [h] at ha; exact if_neg (by omega))]
  simp [h,Nat.factorial]
  ring

#print axioms factorPair
end PairMenu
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

namespace PairMenu
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000


def quote (j : ℕ) : ℕ := if j=0 then 993221953221416341907410248186450511 else 4424134729529040472047717103536793710878

def fee (j : ℕ) :=
  unitPair j (3-j) (1-j) (input 0 false [254,254] []) / 2 +
  unitPair j (3-j) (1-j) (input 0 true [254] [])

theorem tight (j : ℕ) (low : j ≤ 1) :
    (quote j:ℚ) - 1 < fee j * 2^158 ∧ fee j * 2^158 ≤ (quote j:ℚ) := by
  interval_cases j <;> decide +kernel

theorem billPair (c : Context) (com : c.common = 2) (load : c.load = 3)
    (size : occupancy c.blocks = 2) (dark : c.dark = 3-c.active)
    (res : c.recent-ages c.blocks = 1-c.active) :
    PackedRow.run c 3 1 0 (fun _ => 0) 0 {0} ∅ (program 3 0) =
      factor c.blocks * fee c.active := by
  rw [compact_eq c com load,compact, factorPair c size,factorPair c size,dark,res,fee]
  ring

theorem pricePair (c : Context) (com : c.common = 2) (load : c.load = 3)
    (size : occupancy c.blocks = 2) (dark : c.dark = 3-c.active)
    (res : c.recent-ages c.blocks = 1-c.active) (low : c.active ≤ 1)
    (weight : ℕ) (hw : factor c.blocks * 2^22 = (weight:ℚ)) :
    max 0 (PackedRow.run c 3 1 0 (fun _ => 0) 0 {0} ∅ (program 3 0)) * 2^180 ≤
      ((weight * quote c.active:ℕ):ℚ) := by
  rw [billPair c com load size dark res,max_mul_of_nonneg _ _ (by positivity),zero_mul,Nat.cast_mul]
  apply max_le (by positivity)
  have h := mul_le_mul_of_nonneg_left (tight _ low).2 (Nat.cast_nonneg (α:=ℚ) weight)
  rw [←hw] at h
  rw [←hw]
  exact le_trans (by apply le_of_eq; ring) h

#print axioms pricePair
end PairMenu
end Duty
end

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace Pilot
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

def startG (i : Fin 3) : Status := if i=0 then .centered else .pending
def choiceR (i : Fin 3) : Choice := if i=0 then .plain (.initial 4) else .plain .dark
def afterT := afterwards 7 startG defer choiceR
def baseStats := stats 0 startG choiceR afterT (univ \ Cohorts.live afterT)
def actual (j : ℕ) := adjust (radiusAt choiceR) (dataCell 0 choiceR baseStats j)

theorem noExtras (c : Context) (l : ℕ) (b : Fin 4 → ℕ) :
    PackedRow.run c 3 l 0 b 0 {0} ∅ (program 3 0) =
    PackedRow.run c 3 1 0 (fun _ => 0) 0 {0} ∅ (program 3 0) := by
  unfold PackedRow.run PackedRow.oneMask
  simp [earlySlots,Witness.suffix,stackList,PackedRow.fine,
    History2754.firstLoss]

theorem menuBound (j : ℕ) (small : j ≤ 1) :
    menuPrice 0 {0} startG choiceR ∅ 0 j * 2^180 ≤ (PairMenu.quote j : ℚ) := by
  have eq : menuPrice 0 {0} startG choiceR ∅ 0 j =
      max 0 ((actual j).bill 3 0 {0} ∅ (program 3 0)) := by
    simp only [menuPrice,actual,baseStats,afterT,Prod.snd_zero,tsub_zero]
  have wh : (actual j).withheldCount = 0 := by
    change (∑ x,withheld 0 (choiceR x)) = 0
    refine sum_eq_zero fun i _ => ?_
    fin_cases i <;> rfl
  rw [eq,Cell.bill,wh,noExtras]
  suffices ∀ z : Fin 2, max 0 (PackedRow.run (actual z.val).ctx 3 1 0 (fun _ => 0) 0 {0} ∅
      (program 3 0)) * 2^180 ≤ (PairMenu.quote z.val : ℚ) from this ⟨j,by omega⟩
  intro z
  have h := PairMenu.pricePair (actual z.val).ctx (by fin_cases z <;> decide +kernel) (by rfl)
    (by fin_cases z <;> decide +kernel) (by rfl) (by fin_cases z <;> decide +kernel)
    (show z.val ≤ 1 by omega) 1 (by fin_cases z <;> decide +kernel)
  rw [one_mul,show (actual z.val).ctx.active = z.val by rfl] at h
  exact h

theorem dom : Paired.History2754Arrival.domain 7 startG := by
  intro i
  unfold startG
  split <;> trivial

theorem live_eq : (Cohorts.live afterT).card = 1 := by decide +kernel

theorem emptyReached (freq : Code → ℕ) (cs : List Code) : Reached freq cs 0 := by
  induction cs with
  | nil => exact .zero
  | cons c cs ih =>
    have h := Reached.add (c:=c) (k:=0) (mem_range.mpr (by omega)) ih
    simpa using h

#print axioms menuBound
end Pilot
end Duty
end

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace Pilot
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

open RankPacking
theorem rootRates (u : ℕ) :
    rankPrice u ∅ 1 0 0 0 = 343502 / 65610000 ∧
    rankPrice u ∅ 1 0 0 1 = 13095 / 65610000 := by
  have A := rootEq u 0 ∅
  have B := rootEq u 1 ∅
  have e : masksEquiv ∅ = fun _ => false := by funext i;simp [masksEquiv]
  have size : Fintype.card Target = 2025 := by rw [Fintype.card_fin];rfl
  rw [e,rawZero] at A
  rw [e,rawOne] at B
  norm_num [rankDen,size] at A B
  constructor <;> linarith

theorem noExcess (u j : ℕ) (hj : 1 < j) : rankPrice u ∅ 1 0 0 j = 0 := by
  rw [rankPriceExact]
  have e (a : Target) (x : Masks.Mask) : Assignment.coeff (rankFactors u a x 1 0 0) j = 0 :=
    Assignment.vanished _ _ (by simpa [rankFactors] using hj)
  simp [e,avg]

theorem payFirst (u : ℕ) :
    priceRow u 0 {0} startG choiceR ∅ 0 * 2^180 ≤
      (888206340657799846635310695105728636:ℚ) := by
  have eq := reachedDot (m:={0}) u ∅ dom
    (emptyReached (tenFrequency 0 startG choiceR) ten) (by exact Nat.zero_lt_succ 25)
  change priceRow u 0 {0} startG choiceR ∅ 0 =
    ∑ j ∈ range 4, rankPrice u ∅ (Cohorts.live afterT).card 0 0 j *
      menuPrice 0 {0} startG choiceR ∅ 0 j at eq
  rw [eq,live_eq]
  norm_num [sum_range_succ,(rootRates u).1,(rootRates u).2,
    noExcess u 2 (by decide),noExcess u 3 (by decide)]
  have A := menuBound 0 (by decide)
  have B := menuBound 1 (by decide)
  norm_num [PairMenu.quote] at A B
  linarith

#print axioms payFirst
end Pilot
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
