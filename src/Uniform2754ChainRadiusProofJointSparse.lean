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

def integerGroup (n : ℕ) (d : Fin 4) (b lim : ℕ) (l v : Mask)
    (D j a : ℕ) :=
  ∑ B ∈ ([.short,.early,.late] : List Region).toFinset, ∑ r ∈ range (n+1),
    sparseCell n D j a r B (fun z i => initialRows n d (n-b) l B.high z 0 i)
      (fun e i => finalRows n (lateClass v lim) v B.high e a i)

theorem integerGroupEq (n : ℕ) (d : Fin 4) (b lim : ℕ) (l v : Mask)
    (D j a : ℕ) (budget : D+a ≤ n) (hj : j ≤ n) :
    (∑ B ∈ ([.short,.early,.late] : List Region).toFinset, ∑ r ∈ range (n+1),
      ((actualRaw.expand.P n d (n-b) l B r) *
        (actualRaw.expand.T n d lim v B a r)).coeff ((n+1)*D+j)) =
    (integerGroup n d b lim l v D j a : ℚ) / (MenuDP.factor n 0 * MenuDP.factor n a) := by
  simp only [integerGroup,Nat.cast_sum,Finset.sum_div]
  refine sum_congr rfl fun B _ => sum_congr rfl fun r _ => ?_
  rw [terminalCell]
  simp only [actualRaw,integerCellEq,sparseEq budget hj]

def pricedTerm (z : Cell) (n : ℕ) (d : Fin 4) (b : ℕ) (l v : Mask) (D k : ℕ) :=
  ∑ a ∈ range (z.ctx.extra+1), ∑ j ∈ range (n+1),
    (integerGroup n d b z.limit l v D j a : ℚ) /
      (MenuDP.factor n 0 * MenuDP.factor n a) *
    (((D.factorial * z.ctx.extra.descFactorial a : ℕ):ℚ) *
      Signed.mix (sleepers (z.ctx.dark-(D+a)) (z.ctx.recent-k-a))
        (ChainRim.price z.ctx.active) j)

theorem pricedTermEq (z : Cell) (n : ℕ) (d : Fin 4) (b : ℕ) (l v : Mask)
    (D k : ℕ) (budget : D+z.ctx.extra ≤ n) :
    term z.ctx n (actualRaw.expand.P n d (n-b) l)
      (actualRaw.expand.T n d z.limit v) D k = pricedTerm z n d b l v D k := by
  unfold term pricedTerm
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [mem_range] at ha
  conv_lhs => arg 2; ext B; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [←integerGroupEq _ _ _ _ _ _ _ _ _ (by omega) (Nat.le_of_lt_succ (mem_range.mp hj))]
  simp only [sum_mul]

#print axioms pricedTermEq
end Joint
namespace Joint
open Bands.Cohorts.ChainRim

def bandRank (unit s : ℕ) (v : Mask) (p y j : ℕ) : ℚ :=
  if j ≤ s+p then finalLane HistU16B8N1.catalogue unit v s p y j else 0

theorem bandRankOk (u : ℕ) {unit s p y : ℕ} (hu : 0 < unit)
    (hp : s+p ≤ 28) (hy : y ≤ p) (v : Mask) (j : ℕ) :
    rankPrice u v s p y j ≤ bandRank unit s v p y j := by
  have h := ledger allRanks HistU16B8N1.checked hu u 28 le_rfl
  have e : s+(p-y)+y=s+p := by omega
  have eq := Bands.Cohorts.ChainRim.unpack u 8 v 1 s (p-y) y (fun i => if i=j then 1 else 0)
  rw [Nat.sub_add_cancel hy,e] at eq
  rw [rankPrice,eq,bandRank]
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_range,Nat.lt_succ_iff]
  split
  · rename_i hj
    exact (le_max_right _ _).trans (h.last v s p y hy hp j hj)
  exact le_rfl

def sparseTable (unit n : ℕ) (d : Fin 4) (l : Mask) (s b A p t : ℕ) : Channel :=
  fun a D k => ∑ v : Mask, ∑ j ∈ range (n+1),
    let z := neutral n d s 0 b A p t j
    bandRank unit s v p (if a then t else t-1) j * pricedTerm z n d b l v D k / 2048^D

theorem sparseUpper {unit : ℕ} (hu : 0 < unit) (lo : 3 ≤ n) (hi : n ≤ 28)
    {l : Mask} (hl : l ∈ Bands.first d)
    (u s b A : ℕ) (h : s+b ≤ n) (freq : Code → ℕ) (small : mass freq (fun _ => 1) ≤ 28)
    (M : Table n d l s 0 b A) (i : ℕ) :
    coldWeights b A (hotGroups freq) (quietGroups freq) (sharedTable n u d l s 0 b A M) i ≤
      coldWeights b A (hotGroups freq) (quietGroups freq) (sparseTable unit n d l s b A) i := by
  refine coldMonotone freq small ?_ i
  intro p hp t ht a D hD k _
  refine (libraryEnvelope MenuDP.actualRaw.expand MenuDP.menuVerified lo hi hl u s b A
    (bandRank unit s) M p t (by omega) ht (fun v y hy j _ => bandRankOk u hu (by omega) hy v j)
    a (by omega) k).trans ?_
  refine sum_le_sum fun v _ => sum_le_sum fun j _ => ?_
  have ok : D+(neutral n d s 0 b A p t j).ctx.extra ≤ n := by
    change D+(n-s-p-(b-p)) ≤ n
    omega
  dsimp only [atRank]
  rw [pricedTermEq _ _ _ _ _ _ _ _ ok]

#print axioms sparseUpper
end Joint
namespace Joint
open MenuDP
open Bands.Cohorts.ChainRim.Adjusted.Tight

theorem narrowGroup (n : ℕ) (d : Fin 4) (b lim : ℕ) (l v : Mask)
    (D j a : ℕ) (high : D+a < j) : integerGroup n d b lim l v D j a = 0 := by
  simp only [integerGroup,sparseCell,loopEq]
  refine sum_eq_zero fun B _ => sum_eq_zero fun r _ => sum_eq_zero fun x _ =>
    sum_eq_zero fun h hh => ?_
  rw [mem_range] at hh
  split
  · omega
  rfl

def sleepy (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,j => f j
  | n+1,k,j => 2048*sleepy f n (k-1) j +
    (if k=0 then 1 else 8)*sleepy f n (k-1) (j+1)

theorem sleepyBound (f : ℕ → ℕ) {den c : ℕ}
    {n k j : ℕ} (hk : k ≤ n) (hd : 0 < den)
    (base : ∀ i, i ≤ n+j → ChainRim.price c i ≤ (f i : ℚ) / den) :
    Signed.mix (sleepers n k) (ChainRim.price c) j ≤
      (sleepy f n k j : ℚ) / (den*2048^n) := by
  induction n generalizing k j with
  | zero =>
    have h : k=0 := by omega
    simpa [sleepers,h,Signed.mix,sleepy] using base j (by omega)
  | succ n ih =>
    have a := ih (k:=k-1) (j:=j) (by omega) (fun i hi => base i (by omega))
    have b := ih (k:=k-1) (j:=j+1) (by omega) (fun i hi => base i (by omega))
    have eq : Signed.mix (sleepers (n+1) k) (ChainRim.price c) j =
        Signed.mix (sleepers n (k-1)) (ChainRim.price c) j +
        (((if k=0 then 1 else 8 : ℕ):ℚ)/2048) *
          Signed.mix (sleepers n (k-1)) (ChainRim.price c) (j+1) := by
      cases k with
      | zero => simp [sleepers,List.replicate_succ,Signed.mix,unspentFee]
      | succ k => simpa using sleepSucc (n+1) k c j
    rw [eq,sleepy]
    refine (add_le_add a (mul_le_mul_of_nonneg_left b (by positivity))).trans ?_
    rw [pow_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    exact le_of_eq (by field_simp)

open Reentry.Uniform2754.HighSource.Rolling.RimArithmetic

def bare (c i : ℕ) :=
  if 6 ≤ c then if i=0 then denominator 0 else 0 else ChainRim.nums c i

theorem sleepyPrice (n k c j : ℕ) :
    Signed.mix (sleepers n k) (ChainRim.price c) j ≤
      (sleepy (bare c) (max n k) k j : ℚ) / (denominator 0 * 2048^(max n k)) := by
  have hd : 0 < denominator 0 := by unfold denominator; positivity
  have eq : sleepers n k = sleepers (max n k) k := by
    simp only [sleepers,show max n k - k = n-k by omega]
  rw [eq]
  refine sleepyBound (bare c) (le_max_right n k) hd ?_
  intro i _
  unfold ChainRim.price bare
  split
  · have hn : (denominator 0 : ℚ) ≠ 0 := by positivity
    by_cases h : i = 0 <;> simp [pulse0,h,hn]
  exact le_rfl

#print axioms sleepyPrice
end Joint
namespace Joint
open MenuDP
open Bands.Cohorts.ChainRim
open Reentry.Uniform2754.HighSource.Rolling.RimArithmetic

def tailSleep (z : Cell) (D k a : ℕ) :=
  max (z.ctx.dark-(D+a)) (z.ctx.recent-k-a)

def common (unit n : ℕ) :=
  unit * (1024*precision)^(2*n) * denominator 0 * 2048^(4*n)

def dotDigit (z : Cell) (n : ℕ) (d : Fin 4) (b : ℕ) (l v : Mask) (D k a j : ℕ) :=
  integerGroup n d b z.limit l v D j a * (D.factorial * z.ctx.extra.descFactorial a) *
    sleepy (bare z.ctx.active) (tailSleep z D k a) (z.ctx.recent-k-a) j *
      2048^(4*n-(D+a+tailSleep z D k a))

theorem digitScale {n a N D unit x y h R : ℕ}
    (enough : D+a+N ≤ 4*n) (pos : 0 < unit) :
    (R:ℚ)/unit *
      ((x:ℚ)/(MenuDP.factor n 0*MenuDP.factor n a) *
        ((h:ℚ)* ((y:ℚ)/(denominator 0*2048^N)))) / 2048^D =
    ((R * (x*h*y*2048^(4*n-(D+a+N))) : ℕ):ℚ) / common unit n := by
  have hd : (denominator 0 : ℚ) ≠ 0 := by unfold denominator; positivity
  have hp : (precision : ℚ) ≠ 0 := by unfold precision; positivity
  unfold common MenuDP.factor
  push_cast
  rw [show (2048:ℚ)^(4*n) = 2048^(4*n-(D+a+N))*(2048^D*2048^a*2048^N) by
        rw [←pow_add,←pow_add,←pow_add,Nat.sub_add_cancel enough],
      two_mul, pow_add]
  field_simp

def directRank (unit s : ℕ) (v : Mask) (p y j : ℕ) :=
  if j ≤ s+p then finalCost HistU16B8N1.catalogue 8 unit (s+p) (p-y) y j (maskSlot v) else 0

theorem directEq (unit s : ℕ) (v : Mask) (p y j : ℕ) :
    bandRank unit s v p y j = (directRank unit s v p y j : ℚ) / unit := by
  unfold bandRank directRank finalLane
  split <;> simp

def directRow (z : Cell) (n : ℕ) (d : Fin 4) (b : ℕ) (l v : Mask) (D k : ℕ) :=
  ∑ a ∈ range (z.ctx.extra+1), ∑ j ∈ range (n+1), dotDigit z n d b l v D k a j

theorem directRowLe (z : Cell) (n : ℕ) (d : Fin 4) (b : ℕ) (l v : Mask) (D k : ℕ)
    (hD : D ≤ n) (ex : z.ctx.extra ≤ n) (hd : z.ctx.dark ≤ n) (hr : z.ctx.recent ≤ 2*n)
    {unit : ℕ} (hu : 0 < unit) (R : ℕ) :
    (R:ℚ)/unit * pricedTerm z n d b l v D k / 2048^D ≤
      ((R*directRow z n d b l v D k : ℕ):ℚ) / common unit n := by
  have hf (m : ℕ) : 0 < MenuDP.factor n m := factorOk ..
  simp only [pricedTerm,directRow,Nat.cast_sum,mul_sum,Finset.sum_div]
  refine sum_le_sum fun a ha => sum_le_sum fun j _ => ?_
  rw [mem_range] at ha
  have enough : D+a+tailSleep z D k a ≤ 4*n := by unfold tailSleep; omega
  refine le_trans ?_ (digitScale (x:=integerGroup n d b z.limit l v D j a)
    (h:=D.factorial * z.ctx.extra.descFactorial a)
    (y:=sleepy (bare z.ctx.active) (tailSleep z D k a) (z.ctx.recent-k-a) j)
    (R:=R) enough hu).le
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      (div_nonneg (Nat.cast_nonneg _) (mul_nonneg (hf 0).le (hf a).le))) (by positivity))
    (by positivity)
  exact sleepyPrice _ _ _ _

#print axioms directRowLe
end Joint
namespace Joint
open MenuDP

def directTable (unit n : ℕ) (d : Fin 4) (l : Mask)
    (s b A p t : ℕ) (a : Bool) (D k : ℕ) :=
  ∑ v : Mask, ∑ j ∈ range (n+1),
    directRank unit s v p (if a then t else t-1) j *
      directRow (neutral n d s 0 b A p t j) n d b l v D k

def numericTable (unit n : ℕ) (d : Fin 4) (l : Mask)
    (s b A p t : ℕ) : Channel :=
  fun a D k => (directTable unit n d l s b A p t a D k:ℚ) / common unit n

theorem rowsUpper {unit : ℕ} (hu : 0 < unit) {l : Mask} (s b A p t : ℕ)
    (h : s+b ≤ n) (hA : A ≤ b) (a : Bool) (D k : ℕ) (hD : D ≤ b-p) :
    sparseTable unit n d l s b A p t a D k ≤ numericTable unit n d l s b A p t a D k := by
  simp only [sparseTable,numericTable,directTable,Nat.cast_sum,Finset.sum_div,directEq]
  refine sum_le_sum fun v _ => sum_le_sum fun j _ => ?_
  refine directRowLe (neutral n d s 0 b A p t j) n d b l v D k (by omega) ?_ ?_ ?_ hu _
  · change n-s-p-(b-p) ≤ n
    omega
  · change n-j ≤ n
    omega
  · change n-j-(n-s-p)+(n-s-b+A-t) ≤ 2*n
    omega

theorem numericUpper {unit : ℕ} (hu : 0 < unit) (lo : 3 ≤ n) (hi : n ≤ 28)
    {l : Mask} (hl : l ∈ Bands.first d)
    (u s b A : ℕ) (h : s+b ≤ n) (hA : A ≤ b)
    (freq : Code → ℕ) (small : mass freq (fun _ => 1) ≤ 28)
    (M : Table n d l s 0 b A) (i : ℕ) :
    coldWeights b A (hotGroups freq) (quietGroups freq) (sharedTable n u d l s 0 b A M) i ≤
      coldWeights b A (hotGroups freq) (quietGroups freq) (numericTable unit n d l s b A) i := by
  refine (sparseUpper hu lo hi hl u s b A h freq small M i).trans (coldMonotone freq small ?_ i)
  intro p hp t ht a D hD k _
  exact rowsUpper hu _ _ _ _ _ h hA a D k hD

#print axioms numericUpper
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
