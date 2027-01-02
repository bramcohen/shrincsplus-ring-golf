import Uniform2754ChainRadiusProofJointEnvelope22
import Uniform2754ChainRadiusProofJointMixed
import Uniform2754ChainRadiusProofJointOrder
import Uniform2754ChainRimStack
import Uniform2754ChainRimDominates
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
open _root_.RadiusMini.R22

def marks22 : Flags := ![false,false,true,true,true,true]
def freq22 := LatePair.decode 8 0 4 3 marks22

theorem listSums (N : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range N,f i) = ((List.range N).map f).sum := by
  induction N with
  | zero => simp
  | succ N ih => simp only [sum_range_succ,ih,List.range_succ,List.map_append,
      List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,add_zero]

theorem actual22 :
    readPrice 8 _root_.RadiusMini.R22.weight freq22 _root_.RadiusMini.R22.radix = answer := by
  have e : reverseTable 232 _root_.RadiusMini.R22.weight _root_.RadiusMini.R22.radix = rev :=
    listSums _ _
  unfold readPrice
  rw [show 29*8 = (232:ℕ) by decide,e]
  exact _root_.RadiusMini.R22.price.2

theorem scope22 (Y : ℕ → ℕ → Channel)
    (pay : ∀ i ∈ range 233,coldWeights 8 0 (hotGroups freq22)
      (quietGroups freq22) Y i * ((2^320 : ℕ):ℚ) ≤ (_root_.RadiusMini.R22.weight i : ℚ)) :
    lookup 8 0 freq22 Y ≤ (answer:ℚ) / ((2^320 : ℕ):ℚ) := by
  have small : mass freq22 (fun _ => 1) ≤ 28 := by
    rw [(sizes freq22).1,(sizes freq22).2.1,(sizes freq22).2.2.1,(sizes freq22).2.2.2]
    decide +kernel
  have safe : (∑ i ∈ range (29*8+1), _root_.RadiusMini.R22.weight i)*2^128 ≤ _root_.RadiusMini.R22.radix := by
    rw [listSums]
    exact _root_.RadiusMini.R22.price.1
  rw [←actual22]
  exact transfer 8 0 freq22 small Y _ _ (by positivity) (by unfold _root_.RadiusMini.R22.radix;positivity)
    _root_.RadiusMini.R22.weight safe pay

#print axioms actual22
#print axioms scope22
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
open Polynomial

theorem productAbs {x y X Y : ℚ[X]} {q : ℕ} (a : Dominates q x X) (b : Dominates q y Y)
    {i : ℕ} (hi : i ≤ (q+1)*q+q) : |(x*y).coeff i| ≤ (X*Y).coeff i := by
  rw [coeff_mul,coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j hj
  have hm := HasAntidiagonal.mem_antidiagonal.mp hj
  rw [abs_mul]
  exact mul_le_mul (a _ (by omega)) (b _ (by omega)) (abs_nonneg _)
    ((abs_nonneg _).trans (a _ (by omega)))

theorem termAbs (ctx : Context) {q D : ℕ} (hD : D ≤ q) (k : ℕ)
    {x X : EarlyTables} {y Y : LateTables}
    (hx : ∀ b r, r ≤ q → Dominates q (x b r) (X b r))
    (hy : ∀ b s, s ≤ ctx.extra → ∀ r, r ≤ q → Dominates q (y b s r) (Y b s r)) :
    |term ctx q x y D k| ≤ term ctx q X Y D k := by
  unfold term
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  simp only [mem_range] at hs hr hj
  have h := Nat.mul_le_mul_left (q+1) hD
  rw [abs_mul,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (ChainRim.sleepingNN ..))]
  exact mul_le_mul_of_nonneg_right (productAbs (hx b r (by omega)) (hy b s (by omega) r (by omega))
    (by omega)) (mul_nonneg (Nat.cast_nonneg _) (ChainRim.sleepingNN ..))

theorem regular (W : Library) (ready : W.Ready) (lo : 3 ≤ n) (hi : n ≤ 28)
    {l : Mask} (hl : l ∈ Bands.first d) (s b A p t j : ℕ) (v : Mask)
    (c : Certificate (neutral n d s 0 b A p t j) n d l v (program n d))
    {D : ℕ} (hD : D ≤ n) (k : ℕ) :
    let z := neutral n d s 0 b A p t j
    |term z.ctx n c.left c.right D k| ≤
      term z.ctx n (W.P n d (n-b) l) (W.T n d z.limit v) D k := by
  intro z
  have cap : z.limit ≤ n := by
    change (if n-(n-s-p) ≤ 5 then n-(n-s-p) else min n (blockLimit (n-(n-s-p)))) ≤ n
    split <;> omega
  have ex : z.ctx.extra ≤ n := by
    change n-s-p-(b-p) ≤ n
    omega
  refine termAbs z.ctx hD k ?_ ?_
  · intro B r hr i hi'
    rw [c.lead B r i]
    have wh : (neutral n d s 0 b A p t j).withheldCount = (n-b)*(2^(d.val+1)-2) := by
      simp [neutral,adjust,compressed]
    have db : (neutral n d s 0 b A p t j).debits =
        fun i => Wide.demand n (Ordinary2754.cap n) 28 i 8 - n*(2^(i.val+1)-2) := by
      simp [neutral,adjust,compressed]
    rw [wh,db]
    exact ready.front n lo hi d (n-b) (by omega) l hl B r hr i hi'
  intro B a ha r hr i hi'
  rw [c.tail B a r i]
  have same : latePart (neutral n d s 0 b A p t j).ctx B n a r =
      latePart (PackedRow.shell n) B n a r := by
    funext V
    cases V <;> rfl
  rw [same]
  exact ready.rear n lo hi d z.limit cap v B a (ha.trans ex) r hr i hi'

#print axioms regular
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

def libraryTable (W : Library) (n : ℕ) (d : Fin 4) (l : Mask)
    (s b A : ℕ) (R : Mask → ℕ → ℕ → ℕ → ℚ) (p t : ℕ) : Channel :=
  fun a D k => ∑ v : Mask, ∑ j ∈ range (n+1),
    let z := neutral n d s 0 b A p t j
    atRank t (fun y => R v p y j)
      z.ctx n (W.P n d (n-b) l) (W.T n d z.limit v) a D k

theorem libraryEnvelope (W : Library) (ready : W.Ready) (lo : 3 ≤ n) (hi : n ≤ 28)
    {l : Mask} (hl : l ∈ Bands.first d) (u s b A : ℕ)
    (R : Mask → ℕ → ℕ → ℕ → ℚ)
    (M : Table n d l s 0 b A)
    (p t : ℕ) (hp : s+p ≤ n) (ht : t ≤ p)
    (rank : ∀ v y, y ≤ p → ∀ j ≤ n, rankPrice u v s p y j ≤ R v p y j)
    (a : Bool) {D : ℕ} (hD : D ≤ n) (k : ℕ) :
    sharedTable n u d l s 0 b A M p t a D k ≤
      libraryTable W n d l s b A R p t a D k := by
  let y := if a then t else t-1
  have hy : y ≤ p := by unfold y; split <;> omega
  obtain ⟨g,S,dom,hg,hs,hy'⟩ := synthetic hp hy
  refine sum_le_sum fun v _ => sum_le_sum fun j hj => ?_
  have pos : 0 ≤ rankPrice u v s p y j := by
    rw [←hg,←hs,←hy']
    exact rankNN u v S dom j
  have regularBound := regular W ready lo hi hl s b A p t j v (M v p t j) hD k
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans regularBound) pos).trans
    (mul_le_mul_of_nonneg_right (rank v y hy j (Nat.le_of_lt_succ (mem_range.mp hj)))
      ((abs_nonneg _).trans regularBound))

#print axioms libraryEnvelope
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
open Polynomial _root_.Uniform2754.Small.Packed

theorem laneGrowth (freq : Code → ℕ) (n : mass freq (fun _ => 1) ≤ 28)
    (m D : ℕ) : lanePrice (quietGroups freq) 1 m D ≤ lanePrice (hotGroups freq) 1 m D := by
  let poly := fun L : List Group => jointSeries 28 (L.map (setLane 1))
  have read (L : List Group) (sz : jointPack 28 1 (L.map (setLane 1)) < 2^128) :
      lanePrice L 1 m D = (((poly L).coeff (29*D+m) : ℕ):ℚ) := by
    have fit : (poly L).eval 1 < 2^128 := by unfold poly; rw [jointEval]; exact sz
    have eq := polynomial_limb _ _ fit (29*D+m)
    unfold poly at eq
    rw [jointEval] at eq
    exact congrArg (fun x : ℕ => (x:ℚ)) eq
  have sz : jointPack 28 1 ((quietGroups freq).map (setLane 1)) < 2^128 := by
    apply safeLane _ _ (show span (quietGroups freq) ≤ 28 from (spanBound freq n).2)
    simp [quietGroups]
  rw [read _ sz,read _ (hotSize freq n)]
  refine Nat.cast_le.mpr (growsCoeff ?_ _)
  simp only [poly,quietGroups,hotGroups,hotCodes,List.map_cons,List.map_nil,jointSeries,setLane,groupOf]
  refine growsMul (growsRefl _) (growsMul (growsRefl _) (growsMul (growsPow ?_ _) (growsRefl _)))
  exact ⟨Polynomial.C 8 * Polynomial.X^1,by simp [add_comm]⟩

theorem coldMonotone {b A : ℕ} (freq : Code → ℕ) (n : mass freq (fun _ => 1) ≤ 28)
    {Y Z : ℕ → ℕ → Channel}
    (h : ∀ p ≤ b, ∀ t ≤ p, ∀ a D, D ≤ b-p → ∀ k ≤ D, Y p t a D k ≤ Z p t a D k)
    (i : ℕ) :
    coldWeights b A (hotGroups freq) (quietGroups freq) Y i ≤
      coldWeights b A (hotGroups freq) (quietGroups freq) Z i := by
  unfold coldWeights coldPiece
  refine sum_le_sum fun p hp => sum_le_sum fun t ht => sum_le_sum fun D hD => sum_le_sum fun k hk => ?_
  have ht' := mem_range.mp (mem_filter.mp ht).1
  simp only [mem_range] at hp hD hk
  have g := h p (by omega) t (by omega)
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (g false D (by omega) k (by omega)) (sub_nonneg.mpr (laneGrowth freq n t k)))
    (mul_le_mul_of_nonneg_left (g true D (by omega) k (by omega)) (Nat.cast_nonneg _)))
    (by dsimp only; split <;> norm_num)

#print axioms coldMonotone
end Joint
namespace Joint
open MenuDP

def readyTable (n u : ℕ) (d : Fin 4) (l : Mask) (s b A : ℕ) :=
  libraryTable actualRaw.expand n d l s b A (fun v p y j => rankPrice u v s p y j)

theorem readyUpper (lo : 3 ≤ n) (hi : n ≤ 28) {l : Mask} (hl : l ∈ Bands.first d)
    (u s b A : ℕ) (h : s+b ≤ n) (freq : Code → ℕ) (small : mass freq (fun _ => 1) ≤ 28)
    (M : Table n d l s 0 b A) (i : ℕ) :
    coldWeights b A (hotGroups freq) (quietGroups freq) (sharedTable n u d l s 0 b A M) i ≤
      coldWeights b A (hotGroups freq) (quietGroups freq) (readyTable n u d l s b A) i := by
  refine coldMonotone freq small ?_ i
  intro p hp t ht a D hD k _
  exact libraryEnvelope actualRaw.expand menuVerified lo hi hl u s b A _ M p t (by omega) ht
    (fun _ _ _ _ _ => le_rfl) a (by omega) k

theorem receipt22 {w : Window} {E L : ℕ} (ok : Possible 22 0 w E L freq22) {l : Mask} (hl : l ∈ Bands.first 0)
    (M : Table 22 0 l 8 0 8 0)
    (pay : ∀ i ∈ range 233, coldWeights 8 0 (hotGroups freq22) (quietGroups freq22)
      (readyTable 22 16 0 l 8 8 0) i * ((2^320 : ℕ):ℚ) ≤ (_root_.RadiusMini.R22.weight i : ℚ)) :
    histTotal 22 16 0 l freq22 8 0 ≤ (_root_.RadiusMini.R22.answer:ℚ) / ((2^320 : ℕ):ℚ) := by
  have eb : mass freq22 (fun _ => 1) = 8 := by
    rw [(sizes freq22).1,(sizes freq22).2.1,(sizes freq22).2.2.1,(sizes freq22).2.2.2]
    decide +kernel
  have ea : mass freq22 (fun c => c.2.2.2) = 0 := by
    have ht : tierSize freq22 1 = 0 := by rw [(sizes freq22).2.1]; decide +kernel
    rw [←ht,tierSize]
    simp [mass,ten,tier]
  have small := eb.le.trans (show 8 ≤ 28 by decide)
  rw [shareTable ok (by decide) 16 l 8 0 8 0 eb ea (by decide) M]
  apply scope22
  intro i hi
  exact (mul_le_mul_of_nonneg_right
    (readyUpper (by decide) (by decide) hl 16 8 8 0 (by decide) _ small M i)
    (Nat.cast_nonneg _)).trans (pay i hi)

#print axioms receipt22
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
