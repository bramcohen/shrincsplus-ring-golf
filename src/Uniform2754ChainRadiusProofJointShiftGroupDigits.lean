import Uniform2754ChainRadiusProofJointShiftGroup
import Uniform2754ChainRadiusProofJointShiftReady
import Uniform2754ChainRadiusProofJointOwnerUnmuted
import Uniform2754ChainRadiusProofJointOwnerBookMenu
import Uniform2754ChainWarmProofPrune
import Uniform2754ChainRimBooks
import Uniform2754ChainRadiusProofJointMonotoneCore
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

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair
namespace Joint
open MenuDP
open Bands.Cohorts.ChainRim.Adjusted.Tight

open MenuDP.Shift
set_option maxHeartbeats 4000000
set_option maxRecDepth 36000
set_option exponentiation.threshold 1200000

def integerGroupG (f n : ℕ) (d : Fin 4) (b lim : ℕ) (l v : Mask)
    (D j a : ℕ) :=
  ∑ B ∈ ([.short,.early,.late] : List Region).toFinset, ∑ r ∈ range (n+1),
    sparseCell n D j a r B (fun z i => groupInitial f n d (n-b) l B.high z 0 i)
      (fun e i => finalRows4 n (lateClass v lim) v B.high e a i)

theorem integerGroupEqG (f n : ℕ) (d : Fin 4) (b lim : ℕ) (l v : Mask)
    (D j a : ℕ) (budget : D+a ≤ n) (hj : j ≤ n) :
    (∑ B ∈ ([.short,.early,.late] : List Region).toFinset, ∑ r ∈ range (n+1),
      (((groupRaw f).expand.P n d (n-b) l B r) *
        ((groupRaw f).expand.T n d lim v B a r)).coeff ((n+1)*D+j)) =
    (integerGroupG f n d b lim l v D j a : ℚ) / (MenuDP.factor n 0 * MenuDP.factor n a) := by
  simp only [integerGroupG,Nat.cast_sum,Finset.sum_div]
  refine sum_congr rfl fun B _ => sum_congr rfl fun r _ => ?_
  rw [terminalCell]
  simp only [groupRaw,actualRaw4,integerCellEq,sparseEq budget hj]

def pricedTermG (f : ℕ) (z : Cell) (n : ℕ) (d : Fin 4) (b : ℕ) (l v : Mask) (D k : ℕ) :=
  ∑ a ∈ range (z.ctx.extra+1), ∑ j ∈ range (n+1),
    (integerGroupG f n d b z.limit l v D j a : ℚ) /
      (MenuDP.factor n 0 * MenuDP.factor n a) *
    (((D.factorial * z.ctx.extra.descFactorial a : ℕ):ℚ) *
      Signed.mix (sleepers (z.ctx.dark-(D+a)) (z.ctx.recent-k-a))
        (ChainRim.price z.ctx.active) j)

theorem pricedTermEqG (f : ℕ) (z : Cell) (n : ℕ) (d : Fin 4) (b : ℕ) (l v : Mask)
    (D k : ℕ) (budget : D+z.ctx.extra ≤ n) :
    term z.ctx n ((groupRaw f).expand.P n d (n-b) l)
      ((groupRaw f).expand.T n d z.limit v) D k = pricedTermG f z n d b l v D k := by
  unfold term pricedTermG
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [mem_range] at ha
  conv_lhs => arg 2; ext B; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [←integerGroupEqG f _ _ _ _ _ _ _ _ _ (by omega) (Nat.le_of_lt_succ (mem_range.mp hj))]
  simp only [sum_mul]

def dotDigitG (f : ℕ) (z : Cell) (n : ℕ) (d : Fin 4) (b : ℕ) (l v : Mask) (D k a j : ℕ) :=
  integerGroupG f n d b z.limit l v D j a * (D.factorial * z.ctx.extra.descFactorial a) *
    sleepy (bare z.ctx.active) (tailSleep z D k a) (z.ctx.recent-k-a) j *
      2048^(4*n-(D+a+tailSleep z D k a))

def directRowG (f : ℕ) (z : Cell) (n : ℕ) (d : Fin 4) (b : ℕ) (l v : Mask) (D k : ℕ) :=
  ∑ a ∈ range (z.ctx.extra+1), ∑ j ∈ range (n+1), dotDigitG f z n d b l v D k a j

theorem directRowLeG (f : ℕ) (z : Cell) (n : ℕ) (d : Fin 4) (b : ℕ) (l v : Mask) (D k : ℕ)
    (hD : D ≤ n) (ex : z.ctx.extra ≤ n) (hd : z.ctx.dark ≤ n) (hr : z.ctx.recent ≤ 2*n)
    {unit : ℕ} (hu : 0 < unit) (R : ℕ) :
    (R:ℚ)/unit * pricedTermG f z n d b l v D k / 2048^D ≤
      ((R*directRowG f z n d b l v D k : ℕ):ℚ) / common unit n := by
  have hf (m : ℕ) : 0 < MenuDP.factor n m := factorOk ..
  simp only [pricedTermG,directRowG,Nat.cast_sum,mul_sum,Finset.sum_div]
  refine sum_le_sum fun a ha => sum_le_sum fun j _ => ?_
  rw [mem_range] at ha
  have enough : D+a+tailSleep z D k a ≤ 4*n := by unfold tailSleep; omega
  refine le_trans ?_ (digitScale (x:=integerGroupG f n d b z.limit l v D j a)
    (h:=D.factorial * z.ctx.extra.descFactorial a)
    (y:=sleepy (bare z.ctx.active) (tailSleep z D k a) (z.ctx.recent-k-a) j)
    (R:=R) enough hu).le
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      (div_nonneg (Nat.cast_nonneg _) (mul_nonneg (hf 0).le (hf a).le))) (by positivity))
    (by positivity)
  exact sleepyPrice _ _ _ _

def sparseTableG (f unit n : ℕ) (d : Fin 4) (l : Mask) (s b A p t : ℕ) : Channel :=
  fun a D k => ∑ v : Mask, ∑ j ∈ range (n+1),
    bandRank unit s v p (if a then t else t-1) j *
    pricedTermG f (neutral n d s f b A p t j) n d b l v D k / 2048^D

def directTableG (f unit n : ℕ) (d : Fin 4) (l : Mask)
    (s b A p t : ℕ) (a : Bool) (D k : ℕ) :=
  ∑ v : Mask, ∑ j ∈ range (n+1),
    directRank unit s v p (if a then t else t-1) j *
      directRowG f (neutral n d s f b A p t j) n d b l v D k

def numericTableG (f unit n : ℕ) (d : Fin 4) (l : Mask)
    (s b A p t : ℕ) : Channel :=
  fun a D k => (directTableG f unit n d l s b A p t a D k:ℚ) / common unit n

theorem rowsUpperG (f : ℕ) {unit : ℕ} (hu : 0 < unit) {l : Mask} (s b A p t : ℕ)
    (h : s+b ≤ n) (hA : A ≤ b) (a : Bool) (D k : ℕ) (hD : D ≤ b-p) :
    sparseTableG f unit n d l s b A p t a D k ≤ numericTableG f unit n d l s b A p t a D k := by
  simp only [sparseTableG,numericTableG,directTableG,Nat.cast_sum,Finset.sum_div,directEq]
  refine sum_le_sum fun v _ => sum_le_sum fun j _ => ?_
  refine directRowLeG f (neutral n d s f b A p t j) n d b l v D k (by omega) ?_ ?_ ?_ hu _
  · change n-s-p-(b-p) ≤ n
    omega
  · change n-j ≤ n
    omega
  · change n-j-(n-s-p)+(n-s-b+A-t) ≤ 2*n
    omega

#print axioms rowsUpperG
#print axioms pricedTermEqG
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
