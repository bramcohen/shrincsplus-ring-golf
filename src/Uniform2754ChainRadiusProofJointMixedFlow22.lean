import Uniform2754ChainRadiusProofJointGenericCold
import Uniform2754ChainRadiusProofJointHotLift
import Uniform2754ChainRadiusProofJointAllStays22
import Uniform2754ChainRadiusProofJointMixedProof22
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
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
theorem zeroOwners (L : List Assignment.Block) :
    Assignment.aggregate L (fun _ _ => 0) = 0 := by
  induction L with
  | nil => rfl
  | cons c L ih => simp only [Assignment.aggregate,Assignment.category,ih,mul_zero,sum_const_zero]

theorem noSweep (L : List Group) :
    jointSweep L (fun _ _ => 0) = 0 := by
  induction L with
  | nil => rfl
  | cons c L ih => simp only [jointSweep,ih,mul_zero,sum_const_zero]

theorem noLane (cs : List Group) (age m D : ℕ)
    (ha : age ≤ 1) (sz : span cs ≤ 28) (hm : m ≤ 28)
    (same : ∀ c ∈ cs,c.age=age)
    (safe : jointPack (29-age) 1 (cs.map (setLane 1)) < 2^128)
    (excess : span cs < m+D) : lanePrice cs age m D = 0 := by
  rw [←laneRead cs age m D ha sz hm same safe,←noSweep (cs.map (setLane 1))]
  refine sweepCongr _ _ _ fun a L hit => ?_
  have cond : ∀ c ∈ cs.map (setLane 1), c.lane=1 ∧ c.age=age := by
    intro c hc
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hc
    exact ⟨rfl,same t ht⟩
  obtain ⟨⟨u,hu,e,eq⟩,s⟩ := laneHit hit 1 age cond
  have z : span (cs.map (setLane 1)) = span cs := by simp [span,setLane,List.map_map,Function.comp_def]
  rw [←zeroOwners (L.map blocks)]
  apply monoAggregate _ age s
  intro i hi
  rw [if_neg (by omega),mul_zero]

theorem overfull {b A : ℕ} (freq : Code → ℕ) (n : mass freq (fun _ => 1) ≤ 28)
    (eb : mass freq (fun _ => 1) = b) (ea : mass freq (fun c => c.2.2.2) = A)
    (p t D k : ℕ) (hp : p ≤ b) (ht : t ≤ p)
    (bad : ¬(t+k ≤ A ∧ A+(p-t)+(D-k) ≤ b)) (bit : Bool) :
    lots freq (p-t) t bit D k = 0 := by
  have sizes' := sizes freq
  have eq : tierSize freq 1 = A := by rw [←ea];simp [tierSize,mass,ten,tier]
  have x : span (hotGroups freq) = A := by
    simp [span,hotGroups,hotCodes,groupOf];omega
  have y : span (coldGroups freq)+A=b := by
    simp [span,coldGroups,coldCodes,groupOf];omega
  unfold lots
  by_cases h : t+k ≤ A
  · have z := noLane (coldGroups freq) 0 (p-t) (D-k) (by omega) (spanBound freq n).1
      (by omega) (by simp [coldGroups,coldCodes,groupOf]) (coldSize freq n) (by omega)
    simp [z]
  have z := noLane (hotGroups freq) 1 t k (by omega) (spanBound freq n).2
    (by omega) (by simp [hotGroups,hotCodes,groupOf]) (hotSize freq n) (by omega)
  have g := laneGrowth freq n t k
  rw [z] at g
  have g0 := le_antisymm g (show (0:ℚ) ≤ lanePrice (quietGroups freq) 1 t k from Nat.cast_nonneg _)
  simp [z,g0]

theorem reachableLookup {b A : ℕ} (freq : Code → ℕ) (n : mass freq (fun _ => 1) ≤ 28)
    (eb : mass freq (fun _ => 1) = b) (ea : mass freq (fun c => c.2.2.2) = A)
    {Y Z : ℕ → ℕ → Channel}
    (h : ∀ p ≤ b, ∀ t ≤ p, ∀ a D, D ≤ b-p → ∀ k ≤ D, t+k ≤ A →
      A+(p-t)+(D-k) ≤ b → Y p t a D k ≤ Z p t a D k) :
    lookup b A freq Y ≤ lookup b A freq Z := by
  unfold lookup dotCost
  refine sum_le_sum fun p hp => sum_le_sum fun t ht => sum_le_sum fun D hD => sum_le_sum fun k hk => ?_
  have ht' := mem_range.mp (mem_filter.mp ht).1
  simp only [mem_range] at hp hD hk
  by_cases hl : t+k ≤ A ∧ A+(p-t)+(D-k) ≤ b
  · have g (a : Bool) := h p (by omega) t (by omega) a D (by omega) k (by omega) hl.1 hl.2
    exact add_le_add (mul_le_mul_of_nonneg_left (g false)
      (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (laneGrowth freq n t k))))
      (mul_le_mul_of_nonneg_left (g true) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  simp [overfull freq n eb ea p t D k (by omega) (by omega) hl]
#print axioms reachableLookup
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
open Bands.Cohorts.ChainRim
open _root_.Uniform2754.Small.Packed
set_option maxHeartbeats 5000000
set_option maxRecDepth 36000
set_option exponentiation.threshold 900000

theorem oneDirect {u s b A p t D k : ℕ} {bit : Bool}
    (lo : 3 ≤ n) (hi : n ≤ 28) (hl : m ∈ Bands.first d)
    (lim : s+b ≤ n) (ha : A ≤ b) (hp : p ≤ b) (ht : t ≤ p)
    (hD : D ≤ b-p) (M : Table n d m s 0 b A) :
    sharedTable n u d m s 0 b A M p t bit D k ≤ numericTable (2^500) n d m s b A p t bit D k := by
  have hu : 0 < (2:ℕ)^500 := by positivity
  refine le_trans ?_ (rowsUpper hu s b A p t lim ha bit D k hD)
  refine (libraryEnvelope MenuDP.actualRaw.expand MenuDP.menuVerified lo hi hl u s b A
    (bandRank (2^500) s) M p t (by omega) ht (fun v y hy j _ => bandRankOk u hu (by omega) hy v j)
    bit (by omega) k).trans ?_
  refine sum_le_sum fun v _ => sum_le_sum fun j _ => ?_
  have ok : D+(neutral n d s 0 b A p t j).ctx.extra ≤ n := by
    change D+(n-s-p-(b-p)) ≤ n
    omega
  dsimp only [atRank]
  rw [pricedTermEq _ _ _ _ _ _ _ _ ok]

def hotSum (n b s p D A t k : ℕ) (bit : Bool) (d : Fin 4) (l : Mask) (B : ℕ) :=
  ∑ v : Fin 16, 2048^(3*n)*D.factorial *
    limb B (hotPacked n b s p D A t k (if bit then t else t-1) d l v B) (n-(s+p))

def hotTariff (n b s A : ℕ) (d : Fin 4) (l : Mask) (B p t : ℕ) : Channel :=
  fun bit D k =>
    if t+k ≤ A ∧ A+(p-t)+(D-k) ≤ b then
      (hotSum n b s p D A t k bit d l B:ℚ) / common (2^500) n
    else 0

def fitsHot (n b s A : ℕ) (d : Fin 4) (l : Mask) (B : ℕ) :=
  ∀ p ≤ b, ∀ t ≤ p, ∀ bit : Bool, ∀ D ≤ b-p, ∀ k ≤ D,
    t+k ≤ A → A+(p-t)+(D-k) ≤ b →
    ∀ v : Fin 16, hotPacked n b s p D A t k (if bit then t else t-1) d l v 1 < B

theorem hotReceipt {w : Window} {E L u b A s : ℕ} {freq : Code → ℕ}
    (ok : Possible n d w E L freq) (lo : 3 ≤ n) (hi : n ≤ 28)
    (hl : m ∈ Bands.first d) (lim : s+b ≤ n) (ha : A ≤ b)
    (eb : mass freq (fun _ => 1) = b) (ea : mass freq (fun c => c.2.2.2) = A)
    (W : ℕ → ℕ) (S R B : ℕ) (hs : 0 < S) (hr : 0 < R)
    (safe : (∑ i ∈ range (29*b+1), W i)*2^128 ≤ R)
    (fit : fitsHot n b s A d m B)
    (pay : ∀ i ∈ range (29*b+1),
      coldWeights b A (hotGroups freq) (quietGroups freq)
        (hotTariff n b s A d m B) i * S ≤ (W i:ℚ)) :
    histTotal n u d m freq s 0 ≤ (readPrice b W freq R : ℚ) / S := by
  let M := tableDefault n d m s 0 b A
  have small : mass freq (fun _ => 1) ≤ 28 := by omega
  rw [shareTable ok hi u m s 0 b A eb ea lim M]
  refine le_trans (reachableLookup freq small eb ea ?_)
    (transfer b A freq small (hotTariff n b s A d m B) S R hs hr W safe pay)
  intro p hp t ht bit D hd k hk hot cold
  refine (oneDirect lo hi hl lim ha hp ht hd M).trans ?_
  rw [hotTariff,if_pos ⟨hot,cold⟩,numericTable]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (hotTable lim ht hk hot cold hi d m bit B (fit p hp t ht bit D hd k hk hot cold)))
    (Nat.cast_nonneg _)
#print axioms hotReceipt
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
open Paired.Duty
open Bands.Cohorts.ChainRim

variable {incoming first : Bool} {w : Window} {p : Paired.Pick (Fin n)}
    {E L : ℕ} {freq : Code → ℕ}

def offeredAt (n : ℕ) (d : Fin 4) (incoming : Bool) (m : Mask)
    (count b s μ : ℕ) :=
  let f := (Partial.due incoming d m).card
  s+b+f ≤ n ∧ f*2 ≤ count ∧ count < 26+f*2 ∧ f ≤ μ ∧ μ ≤ 2*f ∧ μ+s+b ≤ n

def ValidCell (n u : ℕ) (d : Fin 4) (incoming first : Bool) (count : ℕ)
    (freq : Code → ℕ) (F : Stack) :=
  ∀ m ∈ Paired.Duty.selected d incoming first, ∀ t s, 0 ≤ F m t s ∧
    ∀ μ, offeredAt n d incoming m count (mass freq (fun _ => 1)) s μ →
      histTotal n u d m freq s μ ≤ F m t s

theorem fitsQuote {u count : ℕ} {F : Stack}
    (h : ValidCell n u d incoming first count freq F) (hm : m ∈ Paired.Duty.selected d incoming first)
    (t s : ℕ) : tightQuote n u d freq incoming count m t s ≤ F m t s := by
  obtain ⟨nn,paid⟩ := h m hm t s
  unfold tightQuote
  dsimp only
  split
  · rename_i h
    refine max_le nn (sup'_le _ _ fun j hj => paid _ ?_)
    rw [mem_range] at hj
    unfold offeredAt
    dsimp only
    omega
  exact nn

theorem panelByCell (hi : n ≤ 28) (h : Tagged 7 g w) (hp : Paired.weight g (Event.width i) 7 p ≠ 0)
    {F : Stack}
    (a : ValidCell n (Event.width i) d incoming first (Paired.load p false+Paired.load p true)
      (pickFrequency d g p) F) :
    terminalPanel (Event.width i) 26 d (netComputed guide i n d) incoming first g p ≤
      billEnd (Event.width i) w.k (Paired.load p) d incoming first F := by
  apply radiusStackBound hi h hp
  intro m hm
  obtain ⟨_,le⟩ := tightReceipt (i:=i) (p:=p) (d:=d) (incoming:=incoming)
    (first:=first) h.fit.ready m hm
  constructor
  · exact fun t s => (a m hm t s).1
  intro x l z y eq low
  exact (le x z y eq low).trans (fitsQuote a hm _ _)

theorem packedBill {u s μ b A : ℕ} (ok : Possible n d w E L freq) (hi : n ≤ 28)
    (lim : s+b ≤ n) (eb : mass freq (fun _ => 1) = b)
    (ea : mass freq (fun c => c.2.2.2) = A)
    (W : ℕ → ℕ) (S R : ℕ) (hs : 0 < S) (hr : 0 < R)
    (safe : (∑ i ∈ range (29*b+1), W i)*2^128 ≤ R)
    (pay : ∀ i ∈ range (29*b+1),
      coldWeights b A (hotGroups freq) (quietGroups freq)
        (sharedTable n u d m s μ b A (tableDefault n d m s μ b A)) i * S ≤ (W i:ℚ)) :
    histTotal n u d m freq s μ ≤ (readPrice b W freq R : ℚ) / S := by
  rw [shareTable ok hi u m s μ b A eb ea lim (tableDefault n d m s μ b A)]
  exact transfer b A freq (by omega) _ S R hs hr W safe pay

theorem numericBill {u s b A : ℕ} (ok : Possible n d w E L freq) (lo : 3 ≤ n) (hi : n ≤ 28)
    (hl : m ∈ Bands.first d) (lim : s+b ≤ n) (ha : A ≤ b)
    (eb : mass freq (fun _ => 1) = b)
    (ea : mass freq (fun c => c.2.2.2) = A)
    (W : ℕ → ℕ) (S R unit : ℕ) (hs : 0 < S) (hr : 0 < R) (hu : 0 < unit)
    (safe : (∑ i ∈ range (29*b+1), W i)*2^128 ≤ R)
    (pay : ∀ i ∈ range (29*b+1),
      coldWeights b A (hotGroups freq) (quietGroups freq)
        (numericTable unit n d m s b A) i * S ≤ (W i:ℚ)) :
    histTotal n u d m freq s 0 ≤ (readPrice b W freq R : ℚ) / S := by
  refine packedBill ok hi lim eb ea W S R hs hr safe fun j hj => ?_
  exact (mul_le_mul_of_nonneg_right
    (numericUpper hu lo hi hl u s b A lim ha freq (by omega) _ j) (Nat.cast_nonneg _)).trans (pay j hj)

#print axioms panelByCell
#print axioms numericBill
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
set_option maxHeartbeats 490000
set_option maxRecDepth 34000
set_option exponentiation.threshold 1500000

variable {ratio : ℕ}

theorem mixedRatio22 (hh : Ratio22 m ratio) (unit s p D A t k : ℕ) (bit : Bool) (hd : D ≤ 8) :
    directTable unit 22 0 m s 8 A p t bit D k * 1000000 ≤
      directTable unit 22 0 {0} s 8 A p t bit D k * ratio := by
  simp only [directTable,sum_mul]
  refine sum_le_sum fun v _ => sum_le_sum fun j _ => ?_
  rw [mul_assoc,mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  simp only [directRow,sum_mul]
  refine sum_le_sum fun a _ => sum_le_sum fun k _ => ?_
  unfold dotDigit
  rw [mul_right_comm _ _ 1000000,mul_right_comm _ _ ratio,mul_right_comm _ _ 1000000,mul_right_comm _ _ ratio,mul_right_comm _ _ 1000000,mul_right_comm _ _ ratio]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (groupRatio22 hh _ _ _ _ _ hd)))



abbrev MixedGrid := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ

def WeightedPrices (W : MixedGrid) := ∀ s ≤ 14, ∀ p ≤ 6, ∀ D, 2 ≤ D → D ≤ 8-p →
  ∀ y ≤ p, ∀ γ ≤ 8-p-D,
    _root_.RadiusMini.Mixed.validate s p D y γ (W s p D y γ)

def blendedPrice (W : MixedGrid) (m : Mask) (s A p t : ℕ) : Channel :=
  fun bit D k =>
    if D ≤ 1 then 0 else
      ((W s p D (if bit then t else t-1) (A-t-k) * multiplier m : ℕ):ℚ) /
        (((1000000:ℕ) * 2^320:ℕ):ℚ)

theorem applyRatio {a b x r c : ℕ} (ha : a * 1000000 ≤ b*r)
    (hb : b * 2^320 ≤ x*c) (hc : 0 < (c:ℚ)) :
    (a:ℚ) / c ≤ ((x*r:ℕ):ℚ) / (((1000000:ℕ)*2^320:ℕ):ℚ) := by
  rw [div_le_div_iff₀ hc (by positivity)]
  rw [←Nat.cast_mul,←Nat.cast_mul]
  apply Nat.cast_le.mpr
  rw [←mul_assoc,mul_right_comm x]
  exact (Nat.mul_le_mul_right _ ha).trans
    ((mul_right_comm b r _).le.trans (Nat.mul_le_mul_right r hb))

theorem blendedRow {s A p t D k : ℕ} (bit : Bool)
    (lim : s ≤ 14) (hp : p ≤ 8) (ht : t ≤ p) (hd : D ≤ 8-p) (hk : k ≤ D)
    (hot : t+k ≤ A) (cold : A+(p-t)+(D-k) ≤ 8)
    {W : MixedGrid} (paid : WeightedPrices W) :
    numericTable (2^500) 22 0 m s 8 A p t bit D k ≤ blendedPrice W m s A p t bit D k := by
  simp only [numericTable,blendedPrice]
  have hh : Ratio22 m (multiplier m) :=
    fun big x h hx hp => costLe22 m big (slotPosition m) (placeSlot m) x h hx hp
  split
  · rename_i h
    have a := mixedRatio22 hh (2^500) s p D A t k bit (by omega)
    have z : directTable (2^500) 22 0 {0} s 8 A p t bit D k = 0 := by
      simp only [directTable,directRow,dotDigit,emptyGroup22 _ _ h,zero_mul,sum_const_zero,mul_zero]
    rw [z,zero_mul] at a
    have e : directTable (2^500) 22 0 m s 8 A p t bit D k = 0 := by omega
    rw [e,Nat.cast_zero,zero_div] <;> exact le_rfl
  rename_i h
  have hpos : 0 < (common (2^500) 22 : ℚ) := by
    unfold common Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.denominator MenuDP.precision
    positivity
  exact applyRatio (mixedRatio22 hh (2^500) s p D A t k bit (by omega))
    (Long.mixedAt22 s p D A t k (W s p D (if bit then t else t-1) (A-t-k)) bit lim ht hk hot cold
      (paid s lim p (by omega) D (by omega) hd (if bit then t else t-1) (by split <;> omega)
        (A-t-k) (by omega))) hpos

def blendedQuote (W : MixedGrid) (freq : Code → ℕ) : Stack :=
  fun m _ s => if s ≤ 14 then max 0 (lookup 8 (mass freq (fun c => c.2.2.2)) freq
    (blendedPrice W m s (mass freq (fun c => c.2.2.2)))) else 0

theorem weightedProfile {w : Window} {E L : ℕ} {freq : Code → ℕ}
    (ok : Possible 22 0 w E L freq) (eb : mass freq (fun _ => 1) = 8)
    {W : MixedGrid} (paid : WeightedPrices W) :
    ValidCell 22 16 0 false false (E+L) freq (blendedQuote W freq) := by
  intro m hm t s
  constructor
  · unfold blendedQuote
    split
    · exact le_max_left ..
    exact le_rfl
  intro μ offer
  have hn : (Partial.due false 0 m).card = 0 := by rw [noDue22];rfl
  simp only [offeredAt,eb,hn] at offer
  have hs : s ≤ 14 := by omega
  have e : μ=0 := by omega
  subst μ
  let A := mass freq (fun c => c.2.2.2)
  have ha : A ≤ 8 := by
    have h : A = tierSize freq 1 := by simp [A,mass,tierSize,ten,tier]
    have := sizes freq
    omega
  let M := tableDefault 22 0 m s 0 8 A
  rw [blendedQuote,if_pos hs,shareTable ok (by decide) 16 m s 0 8 A eb rfl (by omega) M]
  refine le_max_of_le_right (reachableLookup (A:=A) freq (by omega) eb rfl ?_)
  intro p hp t ht bit D hd k hk hot cold
  exact (oneDirect (n:=22) (d:=0) (u:=16) (m:=m) (b:=8) (s:=s) (p:=p) (t:=t) (bit:=bit) (D:=D) (k:=k) (by decide) (by decide) (eligible22 m hm) (by omega) ha hp ht hd M).trans
    (blendedRow bit hs hp ht hd hk hot cold paid)
#print axioms weightedProfile
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
