import Uniform2754ChainRimNumeric
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack


def stamp (b : Fin 11) (a : Fin (radix b.val)) (x : Masks.Mask) (r : Run) :=
  (univ.filter fun z => Paths.offerAt b.val (r.atom 1) z ≤ testRank b.val a x).card

theorem stamp_eq (b : Fin 11) (a : Fin (radix b.val)) (x : Masks.Mask) (r : Run) :
    tested b a x r = (stamp b a x r:ℚ)/radix b.val := by
  simp [tested,avg,Masks.ind,stamp]

def rate (v : Status) (A D : Prop) (n : ℕ) (r : Run) :=
  if Cohorts.gate v A D r then
    (if r=.dark then (if v.live then 16 else 65536) else (r.atom 1).copies) *
      (if r.wide then n else 1)
  else 0

theorem rate_eq (v : Status) (A D : Prop) (n : ℕ) (b : Fin 11)
    (a : Fin (radix b.val)) (x : Masks.Mask) (r : Run) :
    ((rate v A D n r * stamp b a x r : ℕ) : ℚ) =
      (↑(16 * radix b.val : ℕ) * (if v.live then 1 else 4096) : ℚ) *
        lineWeight v A D (n:ℚ) b a x r := by
  have pos : 0 < (radix b.val:ℚ) := by exact_mod_cast (Paths.limits b.val).1
  rw [lineWeight,stamp_eq]
  by_cases h : Cohorts.gate v A D r
  · simp only [rate,Masks.ind,if_pos h,unitFee,Nat.cast_mul,Nat.cast_ite,Nat.cast_one]
    split_ifs <;> norm_num <;> field_simp <;> ring
  · simp [rate,Masks.ind,h]

def axisLine (v : Status) (u : ℕ) (A D : Prop) (n : ℕ) (b : Fin 11)
    (a : Fin (radix b.val)) (x : Masks.Mask) : Linear :=
  let M := (Paired.menu v u b.val).toFinset
  let f := fun r => rate v A D n r * stamp b a x r
  ⟨∑ r ∈ M, if still v r then 0 else f r, ∑ r ∈ M, if still v r then f r else 0⟩

theorem axisLine_eq (v : Status) (u : ℕ) (A D : Prop) (n : ℕ) (b : Fin 11)
    (a : Fin (radix b.val)) (x : Masks.Mask) :
    (axisLine v u A D n b a x).poly.map (Nat.castRingHom ℚ) =
    C (↑(16 * radix b.val : ℕ) * (if v.live then 1 else 4096) : ℚ) *
      factor v u A D n b a x := by
  unfold Linear.poly
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_C,Polynomial.map_X]
  simp only [axisLine,factor,map_sum,sum_mul,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  have h := rate_eq v A D n b a x r
  change (Nat.castRingHom ℚ) _ = _ at h
  cases e : still v r <;> simp only [Bool.false_eq_true, if_false, if_true,
    map_zero, zero_mul,zero_add, add_zero,pow_zero,pow_one,mul_one,h,map_mul,mul_assoc]

def maxRate (v : Status) (A D : Prop) [Decidable A] [Decidable D] (n j : ℕ) :=
  let M := if v.live then rootRuns else
    Run.dark :: (activeRuns j false ++ activeRuns j true)
  ∑ r ∈ M.toFinset, @ite ℕ (Cohorts.gate v A D r)
    (by unfold Cohorts.gate; infer_instance)
    ((if r=.dark then (if v.live then 16 else 65536) else (r.atom 1).copies) *
      (if r.wide then n else 1)) 0

theorem axisLine_le (v : Status) (u : ℕ) (A D : Prop) [Decidable A] [Decidable D]
    (n : ℕ) (b : Fin 11) (a : Fin (radix b.val)) (x : Masks.Mask) :
    (axisLine v u A D n b a x).stay + (axisLine v u A D n b a x).follow ≤
      maxRate v A D n (starts u b.val) * radix b.val := by
  unfold axisLine maxRate
  dsimp only
  rw [← sum_add_distrib,sum_mul]
  apply sum_le_sum
  intro r _
  have h : stamp b a x r ≤ radix b.val :=
    (card_le_univ _).trans_eq (Fintype.card_fin _)
  cases still v r <;> simp only [if_true,Bool.false_eq_true,if_false,zero_add,add_zero] <;>
    (by_cases g : Cohorts.gate v A D r <;> simpa [rate,g] using Nat.mul_le_mul_left (rate v A D n r) h)

def priceMax (n j : ℕ) :=
  maxRate .centered False False n j + maxRate .pending True False n j +
    maxRate .pending True True n j

theorem maxAll : (∀ j : Fin 5, priceMax 0 j ≤ 400 ∧ priceMax 2 j ≤ 400 ∧
    priceMax 1 j ≤ 304) := by decide +kernel

def profiles (u : ℕ) (b : Fin 11) (n : ℕ) (x : Masks.Mask)
    (hn : (b.val < 8 ∧ (n=0 ∨ n=2)) ∨ n=1) :
    Profile u b n (16*radix b.val) x where
  data a := ⟨axisLine .centered u False False n b a x,
    axisLine .pending u True False n b a x,
    axisLine .pending u True True n b a x⟩
  centered a := by simpa only [show Status.centered.live=true from rfl,if_true,mul_one]
    using axisLine_eq .centered u False False n b a x
  general a := by simpa only [show Status.pending.live=false from rfl,Bool.false_eq_true,if_false]
    using axisLine_eq .pending u True False n b a x
  late a := by simpa only [show Status.pending.live=false from rfl,Bool.false_eq_true,if_false]
    using axisLine_eq .pending u True True n b a x
  cap a := by
    have hs : starts u b.val < 5 := by unfold starts; split_ifs <;> decide
    have hm := maxAll ⟨_,hs⟩
    have h : priceMax n (starts u b.val) * radix b.val ≤ 620000 := by
      rcases hn with ⟨w,h|h⟩|h
      · subst n
        exact (Nat.mul_le_mul hm.1 (show radix b.val ≤ 1445 by
          simp [radix,w]; split <;> decide)).trans (by decide)
      · subst n
        exact (Nat.mul_le_mul hm.2.1 (show radix b.val ≤ 1445 by
          simp [radix,w]; split <;> decide)).trans (by decide)
      · subst n
        exact (Nat.mul_le_mul hm.2.2 (show radix b.val ≤ 2025 by
          unfold radix; split_ifs <;> decide)).trans (by decide)
    have c := axisLine_le .centered u False False n b a x
    have d := axisLine_le .pending u True False n b a x
    have e := axisLine_le .pending u True True n b a x
    simp only [priceMax,add_mul] at h
    simp only [_root_.Uniform2754.ChainRimPack.Row.size]
    omega

