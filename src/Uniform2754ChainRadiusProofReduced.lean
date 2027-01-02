import Uniform2754ChainRadiusProofCDF
import Uniform2754ChainRadiusProofTable
import Uniform2754ChainRadiusProofRank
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

local notation "K" => Finset.card (Cohorts.live T)
local notation "G" => Bands.Cohorts.Early.shape T

theorem reachedRanks (u : ℕ) (v : Mask) {x : Summary8}
    (dom : Paired.History2754Arrival.domain 7 g)
    (hx : Reached (tenFrequency d g r) ten x) (F : ℕ → ℚ) :
    (evalPowers u 8 v 1 K (x.1 .count) (x.1 .young) F =
      ∑ j ∈ range (n+1), rankPrice u v K (x.1 .count) (x.1 .young) j * F j) ∧
    (∀ j, 0 ≤ rankPrice u v K (x.1 .count) (x.1 .young) j) := by
  obtain ⟨S,h,e⟩ := realize hx (canonical u d dom)
  have eqLive : Cohorts.live G = Cohorts.live T := by
    ext j
    simp [Cohorts.live,Bands.Cohorts.Early.shape]
  rw [←e,stat_pair,←eqLive]
  simp only [count_eq,young_eq]
  exact ⟨expandRanks u v S h F,rankNN u v S h⟩

def menuPrice (d : Fin 4) (m : Mask) (g : Fin n → Status) (r : Fin n → Choice)
    (v : Mask) (x : Summary8) (j : ℕ) :=
  let t := afterwards 7 g defer r
  let base := stats d g r t (univ \ Cohorts.live t)
  max 0 ((adjust (radiusAt r) (dataCell d r (base-x.2) j)).bill n d m v (program n d))

theorem reachedDot (u : ℕ) (v : Mask) {x : Summary8}
    (dom : Paired.History2754Arrival.domain 7 g)
    (hx : Reached (tenFrequency d g r) ten x) (small : x.1 .count < 26) :
    priceRow u d m g r v x =
      ∑ j ∈ range (n+1), rankPrice u v K (x.1 .count) (x.1 .young) j * menuPrice d m g r v x j := by
  have h := reachedRanks u v dom hx (menuPrice d m g r v x)
  rw [priceRow,radiusTab,if_pos small,←h.1]
  apply max_eq_right
  change 0 ≤ evalPowers u 8 v 1 K (x.1 .count) (x.1 .young) (menuPrice d m g r v x)
  rw [h.1]
  exact sum_nonneg fun j _ => mul_nonneg (h.2 j) (le_max_left _ _)

#print axioms reachedDot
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

local notation "K" => Finset.card (Cohorts.live T)
local notation "G" => Bands.Cohorts.Early.shape T

/-- Directed rounding may use a different denominator for each coefficient. -/
structure RankReceipt (u : ℕ) (d : Fin 4) (m : Mask) (g : Fin n → Status)
    (r : Fin n → Choice) (v : Mask) (x : Summary8) (scale price : ℕ) where
  A : ℕ → ℕ
  B : ℕ → ℕ
  D : ℕ → ℕ
  E : ℕ → ℕ
  ticks : ℕ → ℕ
  valid : ∀ j ≤ n, 0 < D j ∧ 0 < E j
  rank : ∀ j ≤ n, rankPrice u v (Cohorts.live (afterwards 7 g defer r)).card (x.1 .count) (x.1 .young) j * D j ≤ (A j : ℚ)
  menu : ∀ j ≤ n, menuPrice d m g r v x j * E j ≤ (B j : ℚ)
  cost : ∀ j ≤ n, A j * B j * scale ≤ ticks j * (D j * E j)
  total : (∑ j ∈ range (n+1), ticks j) ≤ price

theorem RankReceipt.pay {u scale price : ℕ} {v : Mask} {x : Summary8}
    (dom : Paired.History2754Arrival.domain 7 g)
    (hx : Reached (tenFrequency d g r) ten x) (small : x.1 .count < 26)
    (a : RankReceipt u d m g r v x scale price) :
    priceRow u d m g r v x * scale ≤ (price : ℚ) := by
  rw [reachedDot u v dom hx small,sum_mul]
  refine le_trans ?_ (Nat.cast_le.mpr a.total)
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro j hj
  have jn := Nat.le_of_lt_succ (mem_range.mp hj)
  obtain ⟨dpos,epos⟩ := a.valid j jn
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℚ)<(a.D j : ℚ) * a.E j)
  have mn : 0 ≤ menuPrice d m g r v x j := le_max_left _ _
  have h := mul_le_mul (a.rank j jn) (a.menu j jn)
    (mul_nonneg mn (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have pay := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℚ) scale)
  have bound := Nat.cast_le (α:=ℚ) |>.mpr (a.cost j jn)
  simp only [Nat.cast_mul] at bound
  exact le_trans (by convert pay using 1; ring) bound

#print axioms RankReceipt.pay
end Duty
end

section
section
open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open Duty

variable {p : Paired.Pick (Fin n)} {incoming first : Bool} {w : Window}


namespace Duty

theorem combineTicks (prior : Bool) (g : Fin n → Status) (r : Fin n → Choice)
    (P : Bool → Mask → Summary8 → ℕ) (freq : Code → ℕ) :
    forwardingTotal freq (fun v x => P (overflow prior g r (x.1 .count)) v x) =
    forwardingTotal freq (selectTicks prior g r P false) +
    forwardingTotal freq (selectTicks prior g r P true) := by
  unfold forwardingTotal
  rw [←sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [←billAdd]
  apply congrArg (codesBill freq ten)
  funext x
  cases e : overflow prior g r (x.1 .count) <;> simp [selectTicks,e]

def SplitChecks (prior : Bool) (i : Fin 3) (d : Fin 4) (g : Fin n → Status)
    (p : Paired.Pick (Fin n)) (incoming first : Bool) (scale : ℕ) (f : Bool → Ticks) :=
  ∀ m ∈ Paired.Duty.selected d incoming first,
    ∀ x : Bits 4, let l := Partial.due incoming d m
    ∀ a : Paired.Labeling l (Fin n), ∀ y : Paired.Choices g (Event.width i) 7 (stencil 7 x) (Paired.role a),
      p = pickBand g (Paired.picked y) →
      Paired.History2754Arrival.count g (Paired.picked y) < 26+l.card*2 →
      let r := Paired.picked y
      ∃ M : Bool → Mask → Summary8 → ℕ,
        (∀ v (x : Summary8), Reached (tenFrequency d g r) ten x → x.1 .count < 26 →
          priceRow (Event.width i) d m g r v x * scale ≤ (M (overflow prior g r (x.1 .count)) v x : ℚ)) ∧
        ∀ side, forwardingTotal (tenFrequency d g r) (selectTicks prior g r M side) ≤ f side m (Paired.tagOf l r) (Paired.stays r)


theorem combineChecks {prior : Bool} {scale : ℕ} {f : Bool → Ticks}
    (cert : SplitChecks prior i d g p incoming first scale f) :
    IntegerChecks i d g p incoming first scale (f false + f true) := by
  intro m hm x l a y eq low
  obtain ⟨P,pay,price⟩ := cert m hm x a y eq low
  refine ⟨fun v z => P (overflow prior g (Paired.picked y) (z.1 .count)) v z,pay,?_⟩
  rw [combineTicks]
  exact Nat.add_le_add (price false) (price true)

#print axioms combineChecks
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

theorem sleepSix {c : ℕ} (h : 6 ≤ c) (n k : ℕ) :
    Signed.mix (sleepers n k) (ChainRim.price c) = pulse0 := by
  have e : ChainRim.price c = pulse0 := by funext i; simp [ChainRim.price,h]
  funext j
  rw [e,pulseMix]
  simp [sleepers,unspentFee,pulse0]

theorem evaluateSix {c c' : ℕ} (h : 6 ≤ c) (h' : 6 ≤ c')
    (d e N R n H n' H' : ℕ) (cs : List Assignment.Block) (a : ℕ → ℚ) (y : ℕ → ℕ → ℚ) :
    ChainRim.evaluate d e N R n H c cs a y =
    ChainRim.evaluate d e N R n' H' c' cs a y := by
  simp only [ChainRim.evaluate,rowEval,sleepSix h,sleepSix h']

def sixContext (c : Context) : Context := { c with dark := 0, recent := 0, active := 6 }

theorem listSix (c : Context) (h : 6 ≤ c.active) (u v : Cards) (fees : List (Bool → ℚ)) :
    listPrice c u v fees = listPrice (sixContext c) u v fees := by
  unfold listPrice
  dsimp only [sixContext]
  split
  · have same : finalRates (sixContext c) fees.length v.length v =
        finalRates c fees.length v.length v := by cases v <;> rfl
    unfold sixContext at same
    rw [same]
    apply evaluateSix h le_rfl
  · rfl

theorem runSix (c : Context) (h : 6 ≤ c.active) (q limit wh : ℕ) (debits : Fin 4 → ℕ)
    (d : Fin 4) (m v : Mask) (s : Selection) :
    PackedRow.run c q limit wh debits d m v s =
    PackedRow.run (sixContext c) q limit wh debits d m v s := by

  unfold PackedRow.run PackedRow.oneMask PackedRow.finalPrice
  simp only [listSix c h]
  rfl

theorem menuSix (d : Fin 4) (m : Mask) (g : Fin n → Status) (r : Fin n → Choice)
    (v : Mask) (x : Summary8) (j : ℕ) :
    menuPrice d m g r v x j = menuPrice d m g r v x (min j 6) := by
  rcases le_total j 6 with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h]
  let base := stats d g r (afterwards 7 g defer r) (univ \ Cohorts.live (afterwards 7 g defer r))
  let c := fun i => adjust (radiusAt r) (dataCell d r (base-x.2) i)
  change max 0 ((c j).bill n d m v (program n d)) = max 0 ((c 6).bill n d m v (program n d))
  unfold Cell.bill
  rw [runSix (c j).ctx h,runSix (c 6).ctx (by exact le_refl 6)]
  rfl

#print axioms menuSix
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
theorem below_le (a : Target) (x : Masks.Mask) (z : Run) :
    below a x z ≤ Fintype.card Target := by
  unfold below
  calc
    _ ≤ ∑ _i : Target, (1:ℕ) := sum_le_sum fun i _ => by split <;> simp
    _ = _ := by simp

def copyBound (v : Status) (A : Prop) [Decidable A] :=
  ∑ z ∈ (Paired.menu v 0 8).toFinset, if A ∧ z=.dark then 0 else copies v z

theorem centered : copyBound .centered False = 65536 := by decide +kernel
theorem pending : copyBound .pending True ≤ 256 := by decide +kernel

theorem pairBound (v : Status) (u : ℕ) (A D : Prop) [Decidable A] (a : Target) (x : Masks.Mask) :
    polynomial 1 (rawPair v u A D a x) ≤ copyBound v A * Fintype.card Target := by
  have same : Paired.menu v u 8 = Paired.menu v 0 8 := by simp [Paired.menu,Reentry.starts]
  simp only [polynomial,rawPair,copyBound,same,mul_one,←sum_add_distrib,sum_mul]
  apply sum_le_sum
  intro z _
  have eq : (if Cohorts.still v z then 0 else atomPrice v A D a x z) +
      (if Cohorts.still v z then atomPrice v A D a x z else 0) = atomPrice v A D a x z := by
    split <;> simp
  rw [eq,atomPrice]
  split
  · rename_i h
    have ok : ¬ (A ∧ z=.dark) := fun ab => (h.1.mpr ab.1).2 ab.2
    rw [if_neg ok]
    exact Nat.mul_le_mul_left _ (below_le ..)
  · exact Nat.zero_le _

theorem batchBound (u k total young : ℕ) (x : Masks.Mask) :
    batch u k total young 1 x ≤
    Fintype.card Target * (65536 * Fintype.card Target)^k *
      (256 * Fintype.card Target)^(total-young+young) := by
  rw [mul_assoc,pow_add,←mul_assoc (((65536:ℕ)*Fintype.card Target)^k)]
  nth_rw 1 [←card_univ (α:=Target)]
  rw [←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro a _
  apply Nat.mul_le_mul
  · apply Nat.mul_le_mul
    · apply Nat.pow_le_pow_left
      exact (pairBound ..).trans (Nat.mul_le_mul_right _ centered.le)
    · apply Nat.pow_le_pow_left
      exact (pairBound ..).trans (Nat.mul_le_mul_right _ pending)
  · apply Nat.pow_le_pow_left
    exact (pairBound ..).trans (Nat.mul_le_mul_right _ pending)

#print axioms batchBound
end RankPacking
end Duty
end

section
section
open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open Duty

variable {p : Paired.Pick (Fin n)} {incoming first : Bool} {w : Window}


namespace Duty

def RankChecks (prior : Bool) (i : Fin 3) (d : Fin 4) (g : Fin n → Status)
    (p : Paired.Pick (Fin n)) (incoming first : Bool) (scale : ℕ) (f : Bool → Ticks) :=
  ∀ m ∈ Paired.Duty.selected d incoming first,
    ∀ x : Bits 4, let l := Partial.due incoming d m
    ∀ a : Paired.Labeling l (Fin n), ∀ y : Paired.Choices g (Event.width i) 7 (stencil 7 x) (Paired.role a),
      p = pickBand g (Paired.picked y) →
      Paired.History2754Arrival.count g (Paired.picked y) < 26+l.card*2 →
      let r := Paired.picked y
      ∃ M : Bool → Mask → Summary8 → ℕ,
        (∀ v (x : Summary8), Reached (tenFrequency d g r) ten x → x.1 .count < 26 →
          Nonempty (RankReceipt (Event.width i) d m g r v x scale (M (overflow prior g r (x.1 .count)) v x))) ∧
        ∀ side, forwardingTotal (tenFrequency d g r) (selectTicks prior g r M side) ≤ f side m (Paired.tagOf l r) (Paired.stays r)



theorem toSplit {prior : Bool} {scale : ℕ} {f : Bool → Ticks}
    (dom : Paired.History2754Arrival.domain 7 g)
    (cert : RankChecks prior i d g p incoming first scale f) :
    SplitChecks prior i d g p incoming first scale f := by
  intro m hm x l a y eq low
  obtain ⟨M,rows,total⟩ := cert m hm x a y eq low
  refine ⟨M,?_,total⟩
  intro v z hz small
  obtain ⟨rcpt⟩ := rows v z hz small
  exact rcpt.pay dom hz small

theorem rankAsk (prior : Bool) (lim : n ≤ 28) (h : Tagged 7 g w) (D : Menu)
    {scale : ℕ} (hs : 0 < scale)
    (cert : ∀ p : Paired.Pick (Fin n), Paired.weight g (Event.width i) 7 p ≠ 0 →
      ∃ f : Bool → Ticks, RankChecks prior i d g p incoming first scale f ∧
      billEnd (Event.width i) w.k (Paired.load p) d incoming first (tickStack scale (f false + f true)) ≤
        D incoming first w (Paired.load p false) (Paired.load p true)) :
    ask (Event.width i) 26 d (netComputed guide i n d) incoming first g ≤
      refinedTable (Event.width i) n D incoming first w := by

  apply integerAsk lim h D hs
  intro p hp
  obtain ⟨f,hf,c⟩ := cert p hp
  exact ⟨_,combineChecks (toSplit h.fit.ready hf),c⟩

#print axioms rankAsk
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
def bits (k total : ℕ) := 12 + 27*k + 19*total
theorem enough (u k total young : ℕ) (hy : young ≤ total) (x : Masks.Mask) :
    batch u k total young 1 x < 2^bits k total := by
  refine lt_of_le_of_lt (batchBound ..) ?_
  rw [Nat.sub_add_cancel hy,bits,pow_add,pow_add,pow_mul,pow_mul]
  have card : Fintype.card Target = 2025 := by rw [Fintype.card_fin];rfl
  rw [card]
  have hk : 2025 * (65536 * 2025)^k < 2^12 * (2^27)^k := by
    refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by decide : 2025 < 2^12) (by positivity)) ?_
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hk (by positivity)) ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)

local notation "K" => Finset.card (Cohorts.live T)

theorem reachedSize {x : Summary8} (dom : Paired.History2754Arrival.domain 7 g)
    (hx : Reached (tenFrequency d g r) ten x) :
    x.1 .young ≤ x.1 .count ∧ K + x.1 .count ≤ n := by
  obtain ⟨S,h,e⟩ := realize hx (canonical 0 d dom)
  rw [←e,stat_pair]
  simp only [count_eq,young_eq]
  refine ⟨card_le_card inter_subset_left,?_⟩
  have dis : Disjoint (Cohorts.live T) S := by
    refine disjoint_left.mpr fun j l s => ?_
    have off := (eligibleStatus (h s)).1
    exact Bool.false_ne_true (off.symm.trans (mem_filter.mp l).2)
  rw [←card_union_of_disjoint dis]
  simpa using card_le_univ (Cohorts.live T ∪ S)

theorem maxWidth {x : Summary8} (dom : Paired.History2754Arrival.domain 7 g)
    (hx : Reached (tenFrequency d g r) ten x) (lim : n ≤ 28) :
    bits K (x.1 .count) ≤ 768 := by
  have bound := (reachedSize dom hx).2
  unfold bits
  omega

theorem reachedRank {x : Summary8} (dom : Paired.History2754Arrival.domain 7 g)
    (hx : Reached (tenFrequency d g r) ten x) (u : ℕ) (v : Mask) (j scale price : ℕ)
    (ok : numerator 0 K (x.1 .count) (x.1 .young) (2^bits K (x.1 .count)) v j * scale ≤
      (price:ℤ) * denominator K (x.1 .count) (x.1 .young)) :
    rankPrice u v K (x.1 .count) (x.1 .young) j * scale ≤ (price:ℚ) := by
  rw [widths u 0]
  exact payRank _ _ _ _ _ _ _ _ _ (enough _ _ _ _ (reachedSize dom hx).1) ok

theorem receipt {x : Summary8} (dom : Paired.History2754Arrival.domain 7 g)
    (hx : Reached (tenFrequency d g r) ten x) (u : ℕ) (v : Mask) (scale price : ℕ)
    (A B D E ticks : ℕ → ℕ)
    (valid : ∀ j ≤ n, 0 < D j ∧ 0 < E j)
    (rank : ∀ j ≤ n, numerator 0 K (x.1 .count) (x.1 .young) (2^bits K (x.1 .count)) v j * D j ≤
      (A j:ℤ) * denominator K (x.1 .count) (x.1 .young))
    (menu : ∀ j ≤ n, menuPrice d m g r v x j * E j ≤ (B j : ℚ))
    (cost : ∀ j ≤ n, A j * B j * scale ≤ ticks j * (D j * E j))
    (total : (∑ j ∈ range (n+1), ticks j) ≤ price) :
    Nonempty (RankReceipt u d m g r v x scale price) :=
  ⟨⟨A,B,D,E,ticks,valid,fun j hj => reachedRank dom hx u v j _ _ (rank j hj),menu,cost,total⟩⟩

#print axioms receipt
#print axioms reachedRank
#print axioms maxWidth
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
local notation "K" => Finset.card (Cohorts.live T)

/-- Keep the rank numerator exact until the entire menu is billed. -/
def net (n k total young : ℕ) (v : Mask) (B : ℕ → ℕ) : ℤ :=
  ∑ j ∈ range (n+1), numerator 0 k total young (2^bits k total) v j * B (min j 6)

theorem net_eq (u n k total young : ℕ) (hy : young ≤ total) (v : Mask) (B : ℕ → ℕ) :
    (∑ j ∈ range (n+1),rankPrice u v k total young j * (B (min j 6) : ℚ)) =
      (net n k total young v B:ℚ) / denominator k total young := by
  rw [net,Int.cast_sum,sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [widths u 0,price_eq 0 k total young _ v j (enough 0 k total young hy),
    Int.cast_mul,Int.cast_natCast,div_mul_eq_mul_div]

theorem payNet {x : Summary8} (dom : Paired.History2754Arrival.domain 7 g)
    (hx : Reached (tenFrequency d g r) ten x) (small : x.1 .count < 26)
    (u : ℕ) (v : Mask) (scale price E : ℕ) (B : ℕ → ℕ) (valid : 0 < E)
    (menu : ∀ j ≤ 6, menuPrice d m g r v x j * E ≤ (B j : ℚ))
    (cost : net n K (x.1 .count) (x.1 .young) v B * scale ≤
      (price:ℤ) * E * denominator K (x.1 .count) (x.1 .young)) :
    priceRow u d m g r v x * scale ≤ (price:ℚ) := by
  have bound : priceRow u d m g r v x * E ≤
      (net n K (x.1 .count) (x.1 .young) v B:ℚ) / denominator K (x.1 .count) (x.1 .young) := by
    rw [reachedDot _ _ dom hx small,sum_mul,←net_eq u _ _ _ _ (reachedSize dom hx).1]
    apply sum_le_sum
    intro j _
    rw [mul_assoc,menuSix d m g r v x j]
    apply mul_le_mul_of_nonneg_left (menu _ (min_le_right _ _))
    exact (reachedRanks u v dom hx (fun _ => 0)).2 j
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℚ) < E)
  rw [mul_right_comm]
  refine le_trans (mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg _)) ?_
  have hp : 0 < denominator K (x.1 .count) (x.1 .young) := by
    unfold denominator rankDen
    have : 0 < Fintype.card Target := by rw [Fintype.card_fin];decide
    positivity
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact_mod_cast cost

#print axioms payNet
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

theorem fixedInvoice (q z : ℕ) (d : Fin 4) (late : 2 ≤ d.val) (i : ℕ) (hi : 11 ≤ i) :
    Wide.invoice q z 32 d i = Wide.invoice q z 32 d 11 := by
  have e (a : ℕ) (ha : 11 ≤ a) : Wide.depth 32 d a = 8-d.val := by
    unfold Wide.depth
    split_ifs <;> omega
  have zero : 2^(d.val+1) - 2^(9-(8-d.val)) = (0:ℕ) := by
    rw [show 9-(8-d.val)=d.val+1 by omega,Nat.sub_self]
  simp only [Wide.invoice,e i hi,e 11 le_rfl,zero,mul_zero]

theorem floorConst (q z : ℕ) (d : Fin 4) (late : 2 ≤ d.val) (i : ℕ) (hi : 11 ≤ i) :
    History2754.floorDue q z d i = History2754.floorDue q z d 11 := by
  unfold History2754.floorDue
  apply le_antisymm
  · apply le_inf'
    intro j _
    exact inf'_le _ (mem_univ (⟨j.val,by omega⟩ : Fin (i+1)))
  · apply le_inf'
    intro j _
    by_cases small : j.val ≤ 11
    · exact inf'_le _ (mem_univ (⟨j.val,by omega⟩ : Fin (11+1)))
    · dsimp
      rw [fixedInvoice q z d late j.val (by omega)]
      exact inf'_le _ (mem_univ (⟨11,by decide⟩ : Fin (11+1)))

theorem fineConst (q z total i j : ℕ) (hi : 11 ≤ i) (hj : 11 ≤ j)
    (v : Fin 4 → Prop) (rule : Rules) (fuel : ℕ) :
    PackedRow.fine q z total i v rule fuel = PackedRow.fine q z total j v rule fuel := by
  unfold PackedRow.fine
  dsimp only
  split
  · rename_i d _
    split
    · rename_i h
      rw [floorConst q z d h.1 i hi,floorConst q z d h.1 j hj]
    · rfl
  · rfl

theorem runConst (c : Context) (q i j wh : ℕ) (hi : 11 ≤ i) (hj : 11 ≤ j)
    (debits : Fin 4 → ℕ) (d : Fin 4) (m v : Mask) (s : Selection) :
    PackedRow.run c q i wh debits d m v s =
    PackedRow.run c q j wh debits d m v s := by
  unfold PackedRow.run PackedRow.oneMask
  simp only [fineConst _ _ _ i j hi hj]

#print axioms runConst
end Duty
end

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

def menuLimit (n on : ℕ) :=
  if on ≤ 5 then on else if on ≤ 10 then min n 10 else n

def reducedMenu (d : Fin 4) (m : Mask) (g : Fin n → Status) (r : Fin n → Choice)
    (v : Mask) (x : Summary8) (j : ℕ) :=
  let t := afterwards 7 g defer r
  let U := stats d g r t (univ \ Cohorts.live t) - x.2
  let c := adjust (radiusAt r) (dataCell d r U j)
  max 0 (PackedRow.run c.ctx n (menuLimit n (n-U .count)) c.withheldCount c.debits d m v (program n d))

theorem menuLimitEq (d : Fin 4) (m : Mask) (g : Fin n → Status) (r : Fin n → Choice)
    (v : Mask) (x : Summary8) (j : ℕ) :
    menuPrice d m g r v x j = reducedMenu d m g r v x j := by
  let t := afterwards 7 g defer r
  let U := stats d g r t (univ \ Cohorts.live t) - x.2
  let c := adjust (radiusAt r) (dataCell d r U j)
  let on := n-U .count
  change max 0 ((c.bill n d m v (program n d))) =
      max 0 (PackedRow.run c.ctx n (menuLimit n on) c.withheldCount c.debits d m v (program n d))
  have eq : c.limit = if on ≤ 5 then on else min n (blockLimit on) := rfl
  rw [Cell.bill,eq]
  by_cases sm : on ≤ 10
  · simp only [menuLimit,blockLimit,sm,if_true]
    split <;> rfl
  have less : on ≤ n := Nat.sub_le _ _
  rw [if_neg (by omega : ¬on ≤ 5),menuLimit,if_neg (by omega : ¬on ≤ 5),if_neg sm]
  congr 1
  apply runConst
  · simp only [blockLimit,if_neg sm,if_neg (by omega : ¬on ≤ 5)]
    omega
  · omega

namespace RankPacking
local notation "K" => Finset.card (Cohorts.live T)

theorem payReduced {x : Summary8} (dom : Paired.History2754Arrival.domain 7 g)
    (hx : Reached (tenFrequency d g r) ten x) (small : x.1 .count < 26)
    (u : ℕ) (v : Mask) (scale price E : ℕ) (B : ℕ → ℕ) (valid : 0 < E)
    (menu : ∀ j ≤ 6, reducedMenu d m g r v x j * E ≤ (B j : ℚ))
    (cost : net n K (x.1 .count) (x.1 .young) v B * scale ≤
      (price:ℤ) * E * denominator K (x.1 .count) (x.1 .young)) :
    priceRow u d m g r v x * scale ≤ (price:ℚ) := by
  apply payNet dom hx small u v scale price E B valid _ cost
  intro j hj
  rw [menuLimitEq]
  exact menu j hj

#print axioms payReduced
end RankPacking
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
