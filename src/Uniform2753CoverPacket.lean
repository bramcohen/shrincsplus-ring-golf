import Uniform2753PacketFold
import Mathlib.Data.Fin.Tuple.Sort

/-! Compressed terminal majorant for the packet quote at dates 32 through 39.

The tag is `Census.grouped (j/4) false`: age within the current block and
premium, centered as (5,1) and old or free labels as (4,1).
`coverPeak` bounds `packetPeak` for each group by `coverClass / 2048`. The
bound is exact: every group maximum is attained by some menu offer.
`coverQuote` then bounds `packetQuote` by `2 * Profile.quote` for any profile
whose three counts dominate the numbers of labels at class above 4, above 2
and above 1. These are the `high`, `high+mid` and `recent` counts used by
`pack_high_more0.cpp`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource.LateCount.Full
namespace Census
open Reentry.Uniform2754.HighSource
open Reentry.Paired
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest (atTime)
/-- The largest rate per `grouped` class at dates 32 through 39, in units of 1/2048.
    The class depends only on the slot `j % 4` within the block. -/
def coverClass (j : ℕ) (c : ℕ × ℕ) : ℕ :=
  if c.1 = 5 then 2
  else if c.1 ≤ 2 then min 8 (2*c.2)
  else if c.1 = 3 then (if j % 4 = 0 then min 4 (2*c.2) else if j % 4 = 1 then 2 else 1)
  else 1

def coverRow (j r d rad : ℕ) (mark : Bool) : Prop :=
  dated (j+1) r (d:ℤ) ≤
    coverClass j (Census.grouped (j/4) false (.released ((r-1)/4) ((r-1)%4) rad mark)) *
      Reentry.Paired.prepaid rad mark

/-- Every released offer at dates 32 through 39, checked in natural numbers,
    one radius at a time. -/
theorem coverTable1 (j : ℕ) (hj : 32 ≤ j ∧ j ≤ 39) :
    ∀ r : ℕ, r < 41 → ∀ d : ℕ, d < 5 → ∀ m : Bool,
      0 < r ∧ r ≤ j+1 ∧ 1 ≤ d ∧ d ≤ 1 → coverRow j r d 1 m := by
  obtain ⟨lo, hi⟩ := hj
  interval_cases j <;> unfold coverRow <;> decide +kernel

theorem coverTable2 (j : ℕ) (hj : 32 ≤ j ∧ j ≤ 39) :
    ∀ r : ℕ, r < 41 → ∀ d : ℕ, d < 5 → ∀ m : Bool,
      0 < r ∧ r ≤ j+1 ∧ 1 ≤ d ∧ d ≤ 2 → coverRow j r d 2 m := by
  obtain ⟨lo, hi⟩ := hj
  interval_cases j <;> unfold coverRow <;> decide +kernel

theorem coverTable4 (j : ℕ) (hj : 32 ≤ j ∧ j ≤ 39) :
    ∀ r : ℕ, r < 41 → ∀ d : ℕ, d < 5 → ∀ m : Bool,
      0 < r ∧ r ≤ j+1 ∧ 1 ≤ d ∧ ((r-1)%4=0 → m=true) → coverRow j r d 4 m := by
  obtain ⟨lo, hi⟩ := hj
  interval_cases j <;> unfold coverRow <;> decide +kernel

theorem coverOffer (k : Fin 3) {j : ℕ} (hj : 32 ≤ j ∧ j ≤ 39)
    (hs : degreeScale k.val (j+1) = 1) (a : Offer) (hm : a ∈ menuAt j) :
    packetRate k j a / Census.charge a ≤
      (coverClass j (Census.grouped (j/4) false a.1) : ℚ) / 2048 := by
  unfold menuAt at hm
  rcases Finset.mem_insert.mp hm with rfl | hm
  · norm_num [packetRate, Census.charge, coverClass, hs, Census.grouped,
      Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit]
  rcases Finset.mem_insert.mp hm with rfl | hm
  · norm_num [packetRate, Census.charge, coverClass, hs, Census.grouped,
      Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit]
  obtain ⟨⟨r, ⟨rad, mark⟩, d⟩, hv, rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨hprod, hle, hfour⟩ := Finset.mem_filter.mp hv
  simp only [Finset.mem_product, Census.slots, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc,
    Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, and_true] at hprod
  obtain ⟨⟨hr1, hr0⟩, hrad, hd1, hd4⟩ := hprod
  dsimp only at hle hfour ⊢
  have hr : 4*((r-1)/4)+(r-1)%4+1 = r := by omega
  have row : coverRow j r d rad mark := by
    rcases hrad with rfl | rfl | rfl
    · exact coverTable1 j hj r (by omega) d (by omega) mark ⟨hr0, by omega, hd1, by omega⟩
    · exact coverTable2 j hj r (by omega) d (by omega) mark ⟨hr0, by omega, hd1, by omega⟩
    · exact coverTable4 j hj r (by omega) d (by omega) mark ⟨hr0, by omega, hd1, hfour rfl⟩
  unfold coverRow at row
  have pos : 0 < Reentry.Paired.prepaid rad mark := by
    unfold Reentry.Paired.prepaid
    split <;> omega
  have pp : (0:ℚ) < Reentry.Paired.prepaid rad mark := by exact_mod_cast pos
  have cast : (dated (j+1) r (d:ℤ) : ℚ) ≤
      (coverClass j (Census.grouped (j/4) false (.released ((r-1)/4) ((r-1)%4) rad mark)) : ℚ) *
        Reentry.Paired.prepaid rad mark := by exact_mod_cast row
  simp only [packetRate, Census.charge, atTime, hr, hs,
    Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit]
  rw [div_le_div_iff₀ pp (by norm_num)]
  linarith

/-- Peak bound for the tag `grouped b false` at the block `b = j / 4`. -/
theorem coverPeak (k : Fin 3) {j b : ℕ} (hj : 32 ≤ j ∧ j ≤ 39) (hb : b = j / 4)
    (hs : degreeScale k.val (j+1) = 1) (c : ℕ × ℕ) :
    packetPeak k j (Census.grouped b false) c ≤ (coverClass j c : ℚ) / 2048 := by
  subst hb
  dsimp only [packetPeak]
  apply Finset.max'_le
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl | hy
  · positivity
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨hm, rfl⟩ := Finset.mem_filter.mp ha
  exact coverOffer k hj hs a hm

theorem coverClassLe (j : ℕ) (c : ℕ × ℕ) : coverClass j c ≤ 8 := by
  unfold coverClass
  split_ifs <;> omega

theorem coverMono {α : Type} [DecidableEq α] (s : Finset α) {u v : α → ℚ}
    (hu : ∀ i, 0 ≤ u i) (huv : ∀ i, u i ≤ v i) (d : ℕ) :
    orderedCost s u d ≤ orderedCost s v d := by
  unfold orderedCost subsetCost
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sum_le_sum fun t _ => prod_le_prod (fun i _ => hu i) (fun i _ => huv i)

/-- After sorting by rank, a position of rank at most c precedes all larger ranks. -/
theorem coverSorted {n : ℕ} (g : Fin n → ℕ) (c : ℕ) (m : Fin n)
    (hm : g (Tuple.sort g m) ≤ c) :
    m.val < (univ.filter fun a => g a ≤ c).card := by
  have mono := Tuple.monotone_sort g
  have sub : (Iic m).map (Tuple.sort g).toEmbedding ⊆ univ.filter fun a => g a ≤ c := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_map.mp ha
    simp only [mem_filter, mem_univ, true_and]
    exact (mono (mem_Iic.mp hi)).trans hm
  have h := card_le_card sub
  rw [card_map, Fin.card_Iic] at h
  omega

def coverRankRate (c : ℕ) : ℚ := if c = 0 then 8 else if c = 1 then 4 else if c = 2 then 2 else 1

/-- A rate vector bounded by ranks is dominated by any profile whose
    three prefix counts cover the ranks. -/
theorem coverMajor {n : ℕ} (p : Profile) (rank : Fin n → ℕ) (u : Fin n → ℚ)
    (hu : ∀ i, 0 ≤ u i) (hle : ∀ i, u i ≤ coverRankRate (rank i) / 2048)
    (h0 : (univ.filter fun a => rank a ≤ 0).card ≤ p.high)
    (h1 : (univ.filter fun a => rank a ≤ 1).card ≤ p.high + p.mid)
    (h2 : (univ.filter fun a => rank a ≤ 2).card ≤ p.recent) (d : ℕ) :
    orderedCost univ u d ≤ p.coeff n d := by
  let e := (Tuple.sort rank).symm
  rw [← p.permuted e]
  apply coverMono _ hu
  intro a
  refine (hle a).trans (div_le_div_of_nonneg_right ?_ (by norm_num))
  have key (c : ℕ) (hc : rank a ≤ c) :
      (e a).val < (univ.filter fun b => rank b ≤ c).card := by
    apply coverSorted rank c (e a)
    simpa [e] using hc
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  unfold coverRankRate Profile.rate
  split_ifs <;> first | omega | norm_num

def coverRank (v : ℕ) : ℕ := if 4 < v then 0 else if 2 < v then 1 else if 1 < v then 2 else 3

theorem coverRankBound (v : ℕ) (h : v ≤ 8) : (v : ℚ) ≤ coverRankRate (coverRank v) := by
  interval_cases v <;> norm_num [coverRank, coverRankRate]

/-- The compressed terminal majorant at dates 32 and 33. Any profile whose three
    counts dominate the number of labels at class 8, at least 4 and at least 2
    bounds the packet quote. -/
theorem coverQuote (k : Fin 3) {j b n : ℕ} (hj : 32 ≤ j ∧ j ≤ 39) (hb : b = j / 4)
    (f : Fin n → Paired.Status) (p : Profile)
    (h0 : (univ.filter fun a => 4 < coverClass j (Census.grouped b false (f a))).card ≤ p.high)
    (h1 : (univ.filter fun a => 2 < coverClass j (Census.grouped b false (f a))).card ≤
      p.high + p.mid)
    (h2 : (univ.filter fun a => 1 < coverClass j (Census.grouped b false (f a))).card ≤ p.recent)
    (r : ℕ) :
    packetQuote k j (Census.grouped b false) f r ≤ 2 * p.quote k n j r := by
  have hs : degreeScale k.val (j+1) = 1 :=
    scaleLate k ⟨j+1, by omega⟩ (by show 19 ≤ j+1; omega)
  unfold packetQuote Profile.quote
  rw [hs, one_pow, mul_one]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  let v := fun a => coverClass j (Census.grouped b false (f a))
  have iff0 (a : Fin n) : coverRank (v a) ≤ 0 ↔ 4 < v a := by
    unfold coverRank; split_ifs <;> omega
  have iff1 (a : Fin n) : coverRank (v a) ≤ 1 ↔ 2 < v a := by
    unfold coverRank; split_ifs <;> omega
  have iff2 (a : Fin n) : coverRank (v a) ≤ 2 ↔ 1 < v a := by
    unfold coverRank; split_ifs <;> omega
  apply coverMajor p (fun a => coverRank (v a))
  · intro a
    dsimp only [packetPeak]
    exact Finset.le_max' _ _ (mem_insert_self ..)
  · intro a
    refine (coverPeak k hj hb hs _).trans (div_le_div_of_nonneg_right ?_ (by norm_num))
    exact coverRankBound _ (coverClassLe _ _)
  · rw [filter_congr (fun a _ => iff0 a)]; exact h0
  · rw [filter_congr (fun a _ => iff1 a)]; exact h1
  · rw [filter_congr (fun a _ => iff2 a)]; exact h2
#print axioms coverPeak
#print axioms coverQuote
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
