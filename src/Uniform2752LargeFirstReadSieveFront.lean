import Uniform2752LargeFirstReadSievePrices
import Uniform2752InteriorBandRoundPrice
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
noncomputable section
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Uniform2752InteriorBandSieveShortRef (capsOf BinKey menuOf)
open Uniform2752InteriorBandSieveBinsRef (maxGap)
open Uniform2752InteriorBandSieveUpperRef (SCALE CUT Tail levels profilesFor bestAt bestZero mxOf)
open Small.FirstBooks Reentry.LargePort.FirstCover

open Uniform2752InteriorBandSieveUpperRef (ceildiv T)
open Uniform2752InteriorBandSieveBinsRef (FAR NEAR)
namespace Column

def scaled (i n : ℕ) : ℚ := (n : ℚ) / (91 * 26^i) / SCALE

theorem scaled_mono {a b : ℕ} (i : ℕ) (h : a ≤ b) : scaled i a ≤ scaled i b :=
  div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr h)
    (by positivity)) (Nat.cast_nonneg _)

theorem scaled_sum {α : Type} (i : ℕ) (J : Finset α) (f : α → ℕ) :
    scaled i (∑ a ∈ J, f a) = ∑ a ∈ J, scaled i (f a) := by
  rw [scaled,Nat.cast_sum,sum_div,sum_div]
  rfl

theorem scaled_round (i n : ℕ) :
    scaled i n ≤ (ceildiv n (FAR * NEAR * T^i) : ℚ) / SCALE := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h := Later.Fees.round_up n (91*26^i) (by positivity)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat] at h
  exact h

theorem sum_list {α : Type} [DecidableEq α] (L : List α) (f : α → ℕ) :
    ∑ a ∈ L.toFinset, f a ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.toFinset_cons,List.map_cons,List.sum_cons]
    by_cases hit : a ∈ L.toFinset
    · rw [insert_eq_of_mem hit]
      exact ih.trans (Nat.le_add_left _ _)
    rw [sum_insert hit]
    exact Nat.add_le_add_left ih _

theorem range_sum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ range n, f j := by
  rw [← List.sum_toFinset f List.nodup_range,List.toFinset_range]

end Column
end
noncomputable section
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Uniform2752InteriorBandSieveShortRef (capsOf BinKey menuOf)
open Uniform2752InteriorBandSieveBinsRef (maxGap)
open Uniform2752InteriorBandSieveUpperRef (SCALE CUT Tail levels profilesFor bestAt bestZero mxOf)
open Small.FirstBooks Reentry.LargePort.FirstCover

open Uniform2752InteriorBandSieveUpperRef (extraRef)
open Uniform2752InteriorBandSieveShortRef (binKeys)
namespace Column

theorem short_sum (q r col h i : ℕ) :
    ∑ k ∈ keys i, (coefficient k : ℚ) * (columnPrices q r col h i).short k ≤
      scaled i (extraRef q r (capsOf q (FirstBooks.K q)) i h col) := by
  let L := binKeys.filter fun k => k.2.1.length == i && k.2.2.2.1 == col
  let f := fun k : BinKey => if i ≤ h then k.2.2.2.2 * k.2.2.1 * shortCell q r i h k else 0
  refine le_trans ?_ (scaled_mono i (sum_list L f))
  rw [scaled_sum]
  let F := fun k : BinKey => (coefficient k : ℚ) * (columnPrices q r col h i).short k
  have filter : ∑ k ∈ keys i, F k = ∑ k ∈ (keys i).filter (fun k => k.2.2.2.1 = col), F k := by
    symm
    refine sum_subset (filter_subset _ _) fun k hk out => ?_
    have ne : k.2.2.2.1 ≠ col := fun eq => out (mem_filter.mpr ⟨hk,eq⟩)
    simp [F,columnPrices,ne]
  change ∑ k ∈ keys i, F k ≤ _
  rw [filter]
  have eq : (keys i).filter (fun k => k.2.2.2.1 = col) = L.toFinset := by
    ext k
    simp [keys,L,and_assoc]
  rw [eq]
  refine sum_le_sum fun k _ => ?_
  unfold F
  simp only [columnPrices]
  split
  next ok =>
    simp only [f,if_pos ok.2.2,scaled,coefficient,Nat.cast_mul]
    ring_nf
    exact le_rfl
  rw [mul_zero]
  unfold scaled
  positivity

theorem short_zero (q r col h i : ℕ) (hi : 5 < i) :
    ∑ k ∈ keys i, (coefficient k : ℚ) * (columnPrices q r col h i).short k = 0 := by
  simp [columnPrices,not_le.mpr hi]

end Column
end
noncomputable section
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Uniform2752InteriorBandSieveShortRef (capsOf BinKey menuOf)
open Uniform2752InteriorBandSieveBinsRef (maxGap)
open Uniform2752InteriorBandSieveUpperRef (SCALE CUT Tail levels profilesFor bestAt bestZero mxOf)
open Small.FirstBooks Reentry.LargePort.FirstCover

open Uniform2752InteriorBandSieveUpperRef (partialRef)
open Uniform2752InteriorBandSieveExtraGroup (foldl_max_le)
open Uniform2752InteriorBandSieveBinsRef (gapList)
namespace Column

theorem gap_limit (m e : ℕ) : maxGap m e ≤ 128 := by
  rw [maxGap,foldl_max_le]
  refine ⟨Nat.zero_le _,fun g hg => ?_⟩
  exact Nat.le_of_lt_succ (List.mem_range.mp (List.mem_filter.mp hg).1)

def subtotal (q r col h i : ℕ) (p : ℕ × ℕ) :=
  ∑ l ∈ range 129, longCell q r i h p.1 p.2 l * row i p.1 p.2 l col

theorem partial_eq (q r col h i : ℕ) :
    partialRef q r (capsOf q (FirstBooks.K q)) i (h-min i CUT) col =
      ∑ p ∈ range 34 ×ˢ range 3, subtotal q r col h i p := by
  rw [partialRef,range_sum,sum_product]
  refine sum_congr rfl fun m _ => ?_
  rw [range_sum]
  refine sum_congr rfl fun e _ => ?_
  let P := profilesFor q r (capsOf q (FirstBooks.K q)) m e
  by_cases empty : P.isEmpty = true
  · unfold P at empty
    simp [subtotal,longCell,empty]
  simp only [subtotal,longCell,show (profilesFor q r (capsOf q (FirstBooks.K q)) m e).isEmpty ≠ true from empty,
    range_sum]
  rfl

end Column
end
noncomputable section
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Uniform2752InteriorBandSieveShortRef (capsOf BinKey menuOf)
open Uniform2752InteriorBandSieveBinsRef (maxGap)
open Uniform2752InteriorBandSieveUpperRef (SCALE CUT Tail levels profilesFor bestAt bestZero mxOf)
open Small.FirstBooks Reentry.LargePort.FirstCover

open Uniform2752InteriorBandSieveUpperRef (partialRef)
namespace Column

theorem long_subtotal (q r col h i : ℕ) (p : ℕ × ℕ) :
    longBill i (columnPrices q r col h i).long (p.1,p.2,col) ≤
      scaled i (subtotal q r col h i p) := by
  unfold longBill subtotal
  rw [scaled_sum]
  have sub : range (maxGap p.1 p.2 + 1) ⊆ range 129 :=
    range_mono (Nat.succ_le_succ (gap_limit _ _))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by
    unfold scaled
    positivity))
  refine sum_le_sum fun l _ => ?_
  simp only [columnPrices]
  split
  · rw [scaled,Nat.cast_mul]
    exact le_of_eq (by ring)
  rw [mul_zero]
  unfold scaled
  positivity

theorem long_sum (q r col h i : ℕ) :
    ∑ k ∈ domain (min q 33) i, longBill i (columnPrices q r col h i).long k ≤
      scaled i (partialRef q r (capsOf q (FirstBooks.K q)) i (h-min i CUT) col) := by
  let F := longBill i (columnPrices q r col h i).long
  let J := (domain (min q 33) i).filter fun k => k.2.2 = col
  let project := fun k : GroupKey => (k.1,k.2.1)
  have filter : ∑ k ∈ domain (min q 33) i, F k = ∑ k ∈ J, F k := by
    symm
    refine sum_subset (filter_subset _ _) fun k hk out => ?_
    have ne : k.2.2 ≠ col := fun eq => out (mem_filter.mpr ⟨hk,eq⟩)
    simp [F,longBill,columnPrices,ne]
  have sub : J.image project ⊆ range 34 ×ˢ range 3 := by
    intro p hp
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hp
    have d := mem_product.mp (mem_filter.mp (mem_filter.mp hk).1).1
    exact mem_product.mpr ⟨mem_range.mpr (by have := (mem_Icc.mp d.1).2; omega),
      (mem_product.mp d.2).1⟩
  have inj : Set.InjOn project (↑J : Set GroupKey) := by
    intro k hk l hl eq
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    exact Prod.ext a (Prod.ext b ((mem_filter.mp hk).2.trans (mem_filter.mp hl).2.symm))
  change ∑ k ∈ domain (min q 33) i, F k ≤ _
  rw [filter,partial_eq,scaled_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by
    unfold scaled
    positivity))
  rw [sum_image inj]
  refine sum_le_sum fun k hk => ?_
  have eq : k = (k.1,k.2.1,col) :=
    Prod.ext rfl (Prod.ext rfl (mem_filter.mp hk).2)
  exact (congrArg F eq).le.trans (long_subtotal q r col h i (project k))

theorem long_zero (q r col h i : ℕ) (hi : h < min i CUT) :
    ∑ k ∈ domain (min q 33) i, longBill i (columnPrices q r col h i).long k = 0 := by
  simp [longBill,columnPrices,not_le.mpr hi]

end Column
end
noncomputable section
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Uniform2752InteriorBandSieveShortRef (capsOf BinKey menuOf)
open Uniform2752InteriorBandSieveBinsRef (maxGap)
open Uniform2752InteriorBandSieveUpperRef (SCALE CUT Tail levels profilesFor bestAt bestZero mxOf)
open Small.FirstBooks Reentry.LargePort.FirstCover

open Uniform2752InteriorBandSieveUpperRef (extraRef partialRef mainH HRef ceildiv T)
open Uniform2752InteriorBandSieveBinsRef (FAR NEAR)
open Uniform2752InteriorBandSieveShortRef (MAXM)
namespace Column

theorem bill (q r col h : ℕ) (lo : 29 ≤ q) :
    ∑ i ∈ range (1 + min q 33), (columnPrices q r col h i).bill ≤
      (HRef q r (capsOf q (FirstBooks.K q)) h col : ℚ) / SCALE := by
  simp only [Prices.bill,sum_add_distrib,HRef,mainH,range_sum,Nat.cast_add,Nat.cast_sum,
    add_div,sum_div]
  rw [add_comm]
  refine add_le_add (sum_le_sum fun i _ => ?_) ?_
  · split
    · exact (long_sum q r col h i).trans (scaled_round _ _)
    next out =>
      rw [long_zero q r col h i (lt_of_not_ge out),Nat.cast_zero,zero_div]
  let short := fun i => ∑ k ∈ keys i, (coefficient k : ℚ) * (columnPrices q r col h i).short k
  have eq : ∑ i ∈ range (MAXM+1), short i = ∑ i ∈ range (1 + min q 33), short i := by
    refine sum_subset (range_mono (by unfold MAXM; omega)) fun i _ hi => ?_
    exact short_zero q _ _ _ _ (not_lt.mp (mt mem_range.mpr hi))
  rw [← eq]
  exact sum_le_sum fun i _ => (short_sum q r col h i).trans (scaled_round _ _)

end Column
end
noncomputable section
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Uniform2752InteriorBandSieveShortRef (capsOf BinKey menuOf)
open Uniform2752InteriorBandSieveBinsRef (maxGap)
open Uniform2752InteriorBandSieveUpperRef (SCALE CUT Tail levels profilesFor bestAt bestZero mxOf)
open Small.FirstBooks Reentry.LargePort.FirstCover

open Uniform2752InteriorBandSieveUpperRef (upperRef HRef sieveRef)
open Uniform2752InteriorBandSieveExtraGroup (foldl_max_le)
namespace Column

theorem column_max (q r first z h : ℕ) (hz : z < 7) (hh : h ≤ 7) :
    ∑ f ∈ range 3, (if min first 2 ≤ f then
      HRef q r (capsOf q (FirstBooks.K q)) h (7*f+z) else 0) ≤
      (upperRef q r first false (FirstBooks.K q)).getD z 0 := by
  have hf : min first 2 < 3 := by omega
  simp only [upperRef,sieveRef,Bool.false_eq_true,if_false,List.getD_eq_getElem?_getD,
    List.getElem?_map,List.getElem?_range hf,List.getElem?_range hz,Option.map_some,
    Option.getD_some]
  apply ((foldl_max_le _ _ _).mp le_rfl).2
  exact List.mem_map.mpr ⟨h,List.mem_range.mpr (by unfold CUT; omega),range_sum _ _⟩

theorem front (q r first z h : ℕ) (lo : 29 ≤ q) (hz : z < 7) (hh : h ≤ 7) :
    ∑ f ∈ (range 3).filter (min first 2 ≤ ·),
      ∑ i ∈ range (1 + min q 33), (columnPrices q r (7*f+z) h i).bill ≤
    ((upperRef q r first false (FirstBooks.K q)).getD z 0 : ℚ) / SCALE := by
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (column_max q r first z h hz hh)) (Nat.cast_nonneg _))
  rw [sum_filter,Nat.cast_sum,sum_div]
  refine sum_le_sum fun f _ => ?_
  split
  · exact bill q r _ h lo
  simp

end Column
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
