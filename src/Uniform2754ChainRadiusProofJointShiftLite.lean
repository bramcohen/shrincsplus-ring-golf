import Uniform2754ChainRadiusProofJointShiftReady
import Uniform2754ChainRadiusProofJointOwnerLedger
import Uniform2754ChainWarmProofPrune
import Uniform2754ChainRimBooks
import Uniform2754ChainRadiusProofJointMonotone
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
open MenuDP
open Bands.Cohorts.ChainRim.Adjusted.Tight

open MenuDP.Shift
set_option maxHeartbeats 4000000
set_option maxRecDepth 36000
set_option exponentiation.threshold 1200000


def groupInitial (f n : ℕ) (d : Fin 4) (count : ℕ) (m : Mask)
    (big : Bool) (l s j : ℕ) : ℕ :=
  (range (min f (count-f)+1)).sup (fun t => initialRows4 (f+t) n d count m big l s j)

def groupRaw (f : ℕ) : Raw where
  F := fun q d count m big l j => (groupInitial f q d count m big l 0 j : ℚ) / MenuDP.factor l 0
  G := (actualRaw4 f).G

theorem groupFront (f μ q : ℕ) (d : Fin 4) (count : ℕ) (m : Mask) (b : Region) (r : ℕ)
    (lo : f ≤ μ) (hi : μ ≤ 2*f) (lim : μ ≤ count) :
    PackedRow.Bounds q (input4 μ q d count m) (earlyPart (PackedRow.shell q) b q r)
      ((groupRaw f).expand.P q d count m b r) := by
  have x : earlyPart (PackedRow.shell q) b q r = fun x => leftFeature b q r (rawFirst q b.high x) :=
    funext (leftExact b q r)
  rw [x]
  unfold input4
  refine boundFeature (earlyFinite ..) _ _ _ _ _ ?_
  intro l hl j hj
  change |input4 μ q d count m (fun x => rawFirst q b.high x l j)| ≤ _
  rw [earlyEq4]
  apply (le_div_iff₀ (factorOk l 0)).mpr
  have h : |earlyRow4 μ q d count m b.high l 0 j| * MenuDP.factor l 0 ≤
      (initialRows4 μ q d count m b.high l 0 j : ℚ) := by
    simpa only [pow_zero,mul_one] using initialOk4 μ q d count m b.high l hl 0 j
  apply h.trans
  apply Nat.cast_le.mpr
  have valid : μ-f ∈ range (min f (count-f)+1) := mem_range.mpr (by omega)
  have cmp := Finset.le_sup (f:=fun t => initialRows4 (f+t) q d count m b.high l 0 j) valid
  rw [Nat.add_sub_of_le lo] at cmp
  exact cmp

#print axioms groupFront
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
open MenuDP
open Bands.Cohorts.ChainRim.Adjusted.Tight

open MenuDP.Shift
set_option maxHeartbeats 4000000
set_option maxRecDepth 36000
set_option exponentiation.threshold 1200000

theorem groupRegular {f μ : ℕ} (pos : 0 < μ) (lo : f ≤ μ) (hi : μ ≤ 2*f)
    (s b A p t j : ℕ) (v : Mask) (lim : μ ≤ n-b)
    (c : Certificate (neutral n d s μ b A p t j) n d m v (program n d))
    {D : ℕ} (hD : D ≤ n) (k : ℕ) :
    let z := neutral n d s μ b A p t j
    |term z.ctx n c.left c.right D k| ≤
      term z.ctx n ((groupRaw f).expand.P n d (n-b) m)
        ((groupRaw f).expand.T n d z.limit v) D k := by
  intro z
  refine termAbs z.ctx hD k ?_ ?_
  · intro B r hr i hi'
    rw [c.lead B r i]
    exact groupFront f μ n d (n-b) m B r lo hi lim i hi'
  intro B a ha r hr i hi'
  rw [c.tail B a r i]
  have same : latePart (neutral n d s μ b A p t j).ctx B n a r =
      latePart (shell4 n) B n a r := by
    simp only [neutral,adjust,if_neg pos.ne']
    funext V
    cases V <;> rfl
  rw [same]
  exact rear4 f n d z.limit v B a r i hi'

def groupLibrary (μ : ℕ) (W : Library) (n : ℕ) (d : Fin 4) (l : Mask)
    (s b A : ℕ) (R : Mask → ℕ → ℕ → ℕ → ℚ) (p t : ℕ) : Channel :=
  fun a D k => ∑ v : Mask, ∑ j ∈ range (n+1),
    let z := neutral n d s μ b A p t j
    atRank t (fun y => R v p y j)
      z.ctx n (W.P n d (n-b) l) (W.T n d z.limit v) a D k

theorem groupEnvelope {f μ : ℕ} (positive : 0 < μ) (lo : f ≤ μ) (hi : μ ≤ 2*f)
    {l : Mask} (u s b A : ℕ) (lim : μ ≤ n-b)
    (R : Mask → ℕ → ℕ → ℕ → ℚ)
    (M : Table n d l s μ b A)
    (p t : ℕ) (hp : s+p ≤ n) (ht : t ≤ p)
    (rank : ∀ v y, y ≤ p → ∀ j ≤ n, rankPrice u v s p y j ≤ R v p y j)
    (a : Bool) {D : ℕ} (hD : D ≤ n) (k : ℕ) :
    sharedTable n u d l s μ b A M p t a D k ≤
      groupLibrary μ (groupRaw f).expand n d l s b A R p t a D k := by
  let y := if a then t else t-1
  have hy : y ≤ p := by unfold y; split <;> omega
  obtain ⟨g,S,dom,hg,hs,hy'⟩ := synthetic hp hy
  refine sum_le_sum fun v _ => sum_le_sum fun j hj => ?_
  have pos : 0 ≤ rankPrice u v s p y j := by
    rw [←hg,←hs,←hy']
    exact rankNN u v S dom j
  have regularBound := groupRegular positive lo hi s b A p t j v lim (M v p t j) hD k
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans regularBound) pos).trans
    (mul_le_mul_of_nonneg_right (rank v y hy j (Nat.le_of_lt_succ (mem_range.mp hj)))
      ((abs_nonneg _).trans regularBound))

#print axioms groupEnvelope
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

theorem oneDirectG {f μ u s b A p t D k : ℕ} {bit : Bool}
    (pos : 0 < μ) (hi : n ≤ 28) (low : f ≤ μ) (high : μ ≤ 2*f) (cap : μ ≤ n-b)
    (lim : s+b ≤ n) (ha : A ≤ b) (hp : p ≤ b) (ht : t ≤ p)
    (hD : D ≤ b-p) (M : Table n d m s μ b A) :
    sharedTable n u d m s μ b A M p t bit D k ≤ numericTableG f (2^500) n d m s b A p t bit D k := by
  have hu : 0 < (2:ℕ)^500 := by positivity
  refine le_trans ?_ (rowsUpperG f hu s b A p t lim ha bit D k hD)
  refine (groupEnvelope pos low high u s b A cap
    (bandRank (2^500) s) M p t (by omega) ht (fun v y hy j _ => bandRankOk u hu (by omega) hy v j)
    bit (by omega) k).trans ?_
  refine sum_le_sum fun v _ => sum_le_sum fun j _ => ?_
  have ok : D+(neutral n d s μ b A p t j).ctx.extra ≤ n := by
    change D+(n-s-p-(b-p)) ≤ n
    omega
  dsimp only [atRank]
  rw [pricedTermEqG f _ _ _ _ _ _ _ _ ok]
  simp only [pricedTermG,neutral,adjust,compressed,le_refl]


def groupWords (μ n : ℕ) (d : Fin 4) (m : Mask) (R : ℕ) : Tariffs :=
  fun b s A p t bit D k =>
    topDiv (directTableG μ (2^500) n d m s b A p t bit D k) R (common (2^500) n)

def groupsPaid (R : ℕ) : TariffBook :=
  fun _ n d inc _ m _ => groupWords (Partial.due inc d m).card n d m R

theorem groupPositive {R : ℕ} (hr : 0 < R) : PositivePaid R (groupsPaid R) := by
  intro i n d inc fst lo hi m hm s μ f pos low high cap b lim A ha p hp t ht bit D hd k hk hot cold
  have hc : 0 < common (2^500) n := by
    unfold common Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.denominator MenuDP.precision
    positivity
  refine (oneDirectG (n:=n) (d:=d) (u:=Event.width i) (m:=m) (b:=b) (s:=s) (p:=p) (t:=t)
    (bit:=bit) (D:=D) (k:=k) pos hi low high (by omega) (by omega) ha hp ht hd _).trans ?_
  exact topDivEnough _ R _ hr hc

def groupedBook (R : ℕ) : TariffBook := unmuted R (groupsPaid R)
theorem groupedPaid {R : ℕ} (hr : 0 < R) : TariffBookPaid R (groupedBook R) :=
  unmutedPaid hr (groupPositive hr)

#print axioms groupedPaid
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
open MenuDP
open Bands.Cohorts.ChainRim.Adjusted.Tight

open MenuDP.Shift
set_option maxHeartbeats 4000000
set_option maxRecDepth 36000
set_option exponentiation.threshold 1200000


def chosenFees (R n : ℕ) (d : Fin 4) (m : Mask) (f : ℕ) : Tariffs :=
  if f=0 then basicWords n d m R else groupWords f n d m R

def oneBook (R : ℕ) : TariffBook :=
  fun _ n d inc _ m _ => chosenFees R n d m (Partial.due inc d m).card

theorem onePaid {R : ℕ} (hr : 0 < R) : TariffBookPaid R (oneBook R) := by
  intro i n d inc fst lo hi m hm s μ f low high cap
  have ok := groupedPaid hr i n d inc fst lo hi m hm s μ low high cap
  have eq : (Partial.due inc d m).card=0 ↔ μ=0 := by change f=0 ↔ μ=0; omega
  simpa only [oneBook,chosenFees,groupedBook,unmuted,groupsPaid,eq] using ok

theorem flatSelect (n b c f s : ℕ) (x : ℚ) :
    selectPrice n b c f s (fun _ => x) =
      if s+b+f ≤ n ∧ f*2 ≤ c ∧ c < 26+f*2 then x else 0 := by
  unfold selectPrice
  split
  · exact le_antisymm (Finset.sup'_le _ _ (fun _ _ => le_rfl))
      (Finset.le_sup' (fun _ => x) (mem_range.mpr (Nat.zero_lt_succ _)))
  rfl

theorem oneQuote (R : ℕ) (i : Fin 3) (n : ℕ) (d : Fin 4) (inc fst : Bool) (c : ℕ)
    (freq : Code → ℕ) (m : Mask) (a s : ℕ) :
    bookQuote R (oneBook R) i n d inc fst c freq m a s =
      let f := (Partial.due inc d m).card
      let b := mass freq (fun _ => 1)
      if s+b+f ≤ n ∧ f*2 ≤ c ∧ c < 26+f*2 then
        tariffPrice freq s R (chosenFees R n d m f) else 0 := by
  exact flatSelect n (mass freq (fun _ => 1)) c (Partial.due inc d m).card s
    (tariffPrice freq s R (chosenFees R n d m (Partial.due inc d m).card))
#print axioms onePaid
#print axioms oneQuote
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
