import Uniform2754ChainRadiusProofJointGenericCold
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
open Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open Bands.Cohorts.ChainRim Bands.Cohorts.ChainRim.Adjusted.Tight

theorem hotDigitCore {n b s p D a u : ℕ} {A t k : ℕ} (hs : s+b ≤ n) (ht : t ≤ p) (hk : k ≤ D)
    (hhot : t+k ≤ A) (hcold : A+(p-t)+(D-k) ≤ b) (hp : p+D ≤ b)
    (ha : a ≤ n-s-b) (hu : u ≤ s+p) (d : Fin 4) (l v : Mask) (j : ℕ) :
    dotDigit (neutral n d s 0 b A p t u) n d b l v D k a j =
    integerGroup n d b (laneLimit n (s+p)) l v D j a *
      (D.factorial * (n-s-b).descFactorial a) * laneCore n (b-A-(p-t)-(D-k)) (D+a) u j := by
  let z := neutral n d s 0 b A p t u
  have age : z.ctx.recent = n-b+p-u+(A-t) := by
    change n-u-(n-s-p)+(n-s-b+A-t) = _
    omega
  have dark : z.ctx.dark = n-u := rfl
  have active : z.ctx.active = u := rfl
  have extra : z.ctx.extra = n-s-b := by
    change n-s-p-(b-p)=_
    omega
  have live : z.limit = laneLimit n (s+p) := by
    change laneLimit n (n-(n-s-p)) = _
    rw [show n-(n-s-p)=s+p by omega]
  have nap : tailSleep z D k a = n-u-(D+a) := by
    unfold tailSleep
    rw [dark,age]
    omega
  have tag : z.ctx.recent - k - a = n-u-(D+a)-(b-A-(p-t)-(D-k)) := by rw [age];omega
  unfold z at age dark active extra live nap tag
  rw [dotDigit,extra,live,nap,tag,active,laneCore,
      show 4*n-(D+a+(n-u-(D+a)))=3*n+u by omega,mul_assoc (_ * (_ * _)) _ _]
  split
  · rename_i h6
    rw [whenHigh h6]
    split
    · rw [mul_assoc (denominator 0),←pow_add,show n-u-(D+a)+(3*n+u)=4*n-(D+a) by omega]
    simp
  rfl

def hotMixCore (n live p y δ h : ℕ) (v : Mask) (unit j : ℕ) :=
  ∑ u ∈ range (live+1),
    finalCost HistU16B8N1.catalogue 8 unit live (p-y) y u (Bands.Cohorts.ChainRim.maskSlot v)
      * laneCore n δ h u j

def hotRowCore (n b s p D A t k y : ℕ) (d : Fin 4) (l v : Mask) (unit : ℕ) :=
  ∑ a ∈ range (n-s-b+1),∑ j ∈ range (D+a+1),
    integerGroup n d b (laneLimit n (s+p)) l v D j a *
     (D.factorial * (n-s-b).descFactorial a) * hotMixCore n (s+p) p y (b-A-(p-t)-(D-k)) (D+a) v unit j

theorem hotCollapse {n b s p D : ℕ} {A t k : ℕ} (hs : s+b ≤ n) (ht : t ≤ p) (hk : k ≤ D)
    (hhot : t+k ≤ A) (hcold : A+(p-t)+(D-k) ≤ b) (hp : p+D ≤ b)
    (d : Fin 4) (l : Mask) (unit : ℕ) (bit : Bool) :
    directTable unit n d l s b A p t bit D k =
      ∑ v : Mask, hotRowCore n b s p D A t k (if bit then t else t-1) d l v unit := by
  have ex (u : ℕ) : (neutral n d s 0 b A p t u).ctx.extra = n-s-b := by
    change n-s-p-(b-p)=_
    omega
  refine sum_congr rfl fun v _ => ?_
  rw [←sum_subset (range_mono (show s+p+1 ≤ n+1 by omega)) (by
    intro u _ hu
    rw [mem_range] at hu
    simp [directRank,show ¬u ≤ s+p by omega])]
  simp only [directRow,ex,mul_sum,hotRowCore,hotMixCore]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [mem_range] at ha
  rw [sum_comm]
  refine Eq.trans (sum_subset (range_mono (show D+a+1 ≤ n+1 by omega)) ?_).symm ?_
  · intro j _ hj
    rw [mem_range] at hj
    refine sum_eq_zero fun u hu => ?_
    rw [mem_range] at hu
    rw [hotDigitCore hs ht hk hhot hcold hp (by omega) (by omega),narrowGroup _ _ _ _ _ _ _ _ _ (by omega),
      zero_mul,zero_mul,mul_zero]
  refine sum_congr rfl fun j hj => sum_congr rfl fun u hu => ?_
  rw [mem_range] at hu
  rw [hotDigitCore hs ht hk hhot hcold hp (by omega) (by omega)]
  simp only [directRank,if_true,if_pos (show u ≤ s+p by omega),Nat.sub_zero]
  ring
#print axioms hotCollapse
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
open Polynomial _root_.Uniform2754.Small.Packed
def hotBasisPoly (R D δ γ : ℕ) (g : ℕ → ℕ → ℕ) (f : ℕ → ℕ) : ℕ[X] :=
  ∑ a ∈ range (R+1), Polynomial.C (R.descFactorial a) *
    (reversePoly (D+a) (g a) * mixPolynomial (R+D+δ+γ) δ (γ+(R-a)) f)

def hotBasisPack (R D δ γ : ℕ) (g : ℕ → ℕ → ℕ) (f : ℕ → ℕ) (B : ℕ) :=
  (∑ a ∈ range (R+1), R.descFactorial a *
    reverseTable (D+a) (g a) B * (2048*B+8)^(γ+(R-a))) *
  (∑ j ∈ range (R+D+δ+γ+1), f j * B^j) * (2048*B+1)^δ

theorem hotBasisEval (R D δ γ : ℕ) (g : ℕ → ℕ → ℕ) (f : ℕ → ℕ) (B : ℕ) :
    (hotBasisPoly R D δ γ g f).eval B = hotBasisPack R D δ γ g f B := by
  simp only [hotBasisPoly,hotBasisPack,mixPolynomial,reversePoly,reverseTable,seriesTo,stepPoly,
    eval_finsetSum,eval_mul,eval_add,eval_C,eval_pow,eval_X]
  conv_rhs => rw [mul_assoc,sum_mul]
  refine sum_congr rfl fun a ha => ?_
  ring

theorem hotBasisCoeff (R D δ γ : ℕ) (g : ℕ → ℕ → ℕ) (f : ℕ → ℕ) :
    (hotBasisPoly R D δ γ g f).coeff (R+D+δ+γ) =
      ∑ a ∈ range (R+1),R.descFactorial a *
        ∑ j ∈ range (D+a+1), g a j * liftRow 8 (liftRow 1 f δ) (γ+(R-a)) j := by
  rw [hotBasisPoly,finsetSum_coeff]
  refine sum_congr rfl fun a ha => ?_
  rw [mem_range] at ha
  rw [coeff_C_mul,show R+D+δ+γ=D+a+δ+(γ+(R-a)) by omega,pairCoeff]


theorem hotBasisMono {f g : ℕ → ℕ} (h : ∀ j, f j ≤ g j) (R D δ γ : ℕ) (A : ℕ → ℕ → ℕ) :
    (hotBasisPoly R D δ γ A f).coeff (R+D+δ+γ) ≤ (hotBasisPoly R D δ γ A g).coeff (R+D+δ+γ) := by
  rw [hotBasisCoeff,hotBasisCoeff]
  exact sum_le_sum fun a _ => Nat.mul_le_mul_left _ (sum_le_sum fun j _ =>
    Nat.mul_le_mul_left _ (liftMono (liftMono h 1 δ) 8 (γ+(R-a)) j))

#print axioms hotBasisMono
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
open Bands.Cohorts.ChainRim Bands.Cohorts.ChainRim.Adjusted.Tight
open _root_.Uniform2754.Small.Packed
set_option maxHeartbeats 5000000
set_option maxRecDepth 36000
set_option exponentiation.threshold 900000

def hotRepeated (live p y : ℕ) (v : Mask) (unit j : ℕ) :=
  ∑ u ∈ range (live+1), (finalCost HistU16B8N1.catalogue 8 unit live (p-y) y u
      (Bands.Cohorts.ChainRim.maskSlot v) * 2048^u) * sleepy (bare u) (live-u) (live-u) j

theorem hotSharedMix {n live δ h t : ℕ} (eq : live+δ+t+h=n) (p y : ℕ) (v : Mask)
    (unit j : ℕ) :
    hotMixCore n live p y δ h v unit j =
      2048^(3*n) * liftRow 8 (liftRow 1 (hotRepeated live p y v unit) δ) t j := by
  have h1 : liftRow 1 (hotRepeated live p y v unit) δ =
      fun j => ∑ u ∈ range (live+1),
        liftRow 1 (fun i => (finalCost HistU16B8N1.catalogue 8 unit live (p-y) y u
          (Bands.Cohorts.ChainRim.maskSlot v) * 2048^u) * sleepy (bare u) (live-u) (live-u) i) δ j := by
    funext i
    exact liftSum _ _ _ _ _
  rw [hotMixCore,h1,liftSum,mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [factorLane eq (Nat.le_of_lt_succ (mem_range.mp hu))]
  have pull (a : ℕ) (f : ℕ → ℕ) : liftRow 1 (fun i => a * f i) δ =
      fun i => a * liftRow 1 f δ i := by funext i;exact liftMul .. 
  rw [pull _ (fun i => sleepy (bare u) (live-u) (live-u) i),liftMul _ _ _ t j]
  ring
def hotRank (s p y : ℕ) (m : Fin 16) (j : ℕ) :=
  ∑ u ∈ range (s+p+1), WarmCore.amount (WarmCore.Cube16B8.data (s+p) p y) (m.val*(s+p+1)+u) *
    2048^u * sleepy (bare u) (s+p-u) (s+p-u) j

theorem hotRankUpper (s p y : ℕ) (m : Fin 16) (hy : y ≤ p) (hsp : s+p ≤ 28) (j : ℕ) :
    hotRepeated (s+p) p y (Bands.Cohorts.ChainRim.masked m) (2^500) j ≤ hotRank s p y m j := by
  unfold hotRepeated hotRank
  rw [maskBack]
  refine sum_le_sum fun u hu => Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
  have h := Narrow.Carry.lastLayer WarmCore.Cube16B8.valid hsp hy
    (Nat.le_of_lt_succ (mem_range.mp hu)) m
  exact h


theorem hotRowPoly {n b s p D A t k : ℕ} (hs : s+b ≤ n) (ht : t ≤ p) (hk : k ≤ D)
    (hhot : t+k ≤ A) (hcold : A+(p-t)+(D-k) ≤ b)
    (d : Fin 4) (l v : Mask) (unit y : ℕ) :
    hotRowCore n b s p D A t k y d l v unit =
      2048^(3*n)*D.factorial * (hotBasisPoly (n-s-b) D (b-A-(p-t)-(D-k)) (A-t-k)
        (laneTickets n b s p D d l v)
        (hotRepeated (s+p) p y v unit)).coeff (n-(s+p)) := by
  rw [show n-(s+p)=n-s-b+D+(b-A-(p-t)-(D-k))+(A-t-k) by omega,hotBasisCoeff,mul_sum,hotRowCore]
  refine sum_congr rfl fun a ha => ?_
  rw [mem_range] at ha
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have e : s+p+(b-A-(p-t)-(D-k))+(A-t-k+(n-s-b-a))+(D+a)=n := by omega
  rw [hotSharedMix e,laneTickets]
  ring
def hotPacked (n b s p D A t k y : ℕ) (d : Fin 4) (l : Mask) (m : Fin 16) (B : ℕ) :=
    hotBasisPack (n-s-b) D (b-A-(p-t)-(D-k)) (A-t-k)
      (laneTickets n b s p D d l (Bands.Cohorts.ChainRim.masked m))
      (hotRank s p y m) B

theorem hotUpper {n b s p D A t k y : ℕ} (hs : s+b ≤ n) (ht : t ≤ p) (hk : k ≤ D)
    (hhot : t+k ≤ A) (hcold : A+(p-t)+(D-k) ≤ b) (hn : n ≤ 28) (hy : y ≤ p)
    (d : Fin 4) (l : Mask) (m : Fin 16) (B : ℕ)
    (fit : hotPacked n b s p D A t k y d l m 1 < B) :
    hotRowCore n b s p D A t k y d l (Bands.Cohorts.ChainRim.masked m) (2^500) ≤
      2048^(3*n)*D.factorial * limb B (hotPacked n b s p D A t k y d l m B) (n-(s+p)) := by
  unfold hotPacked at *
  rw [←hotBasisEval] at fit
  rw [hotRowPoly hs ht hk hhot hcold,←hotBasisEval,polynomial_limb _ _ fit,show n-(s+p)=n-s-b+D+(b-A-(p-t)-(D-k))+(A-t-k) by omega]
  exact Nat.mul_le_mul_left _ (hotBasisMono (hotRankUpper s p y m hy (by omega)) _ _ _ _ _)

theorem hotTable {n b s p D A t k : ℕ} (hs : s+b ≤ n) (ht : t ≤ p) (hk : k ≤ D)
    (hhot : t+k ≤ A) (hcold : A+(p-t)+(D-k) ≤ b) (hn : n ≤ 28)
    (d : Fin 4) (l : Mask) (bit : Bool) (B : ℕ)
    (fit : ∀ m : Fin 16,hotPacked n b s p D A t k (if bit then t else t-1) d l m 1 < B) :
    directTable (2^500) n d l s b A p t bit D k ≤
      ∑ m : Fin 16,2048^(3*n)*D.factorial *
      limb B (hotPacked n b s p D A t k (if bit then t else t-1) d l m B) (n-(s+p)) := by
  rw [hotCollapse hs ht hk hhot hcold (by omega),←Equiv.sum_comp slotEquiv]
  exact sum_le_sum fun m _ => hotUpper hs ht hk hhot hcold hn (by split <;> omega) d l m B (fit m)
#print axioms hotTable
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
