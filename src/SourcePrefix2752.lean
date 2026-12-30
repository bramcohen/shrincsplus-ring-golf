import SourceScans2752

/-! SourceLean2752.md, Prefix with no rounding of intermediate states. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1500
namespace FoldFees

abbrev stage (p : ℕ) : Fin 11 := ⟨7-(p+1),by omega⟩

def prefixUnit (k : Fin 3) (q : ℕ) : ℕ → ℕ
  | 0 => 2^1278
  | p+1 => (ratio k (stage p)).2^q * (2^500 * prefixUnit k q p)

theorem prefixUnit_pos (k : Fin 3) (q p : ℕ) : 0 < prefixUnit k q p := by
  induction p with
  | zero => rw [prefixUnit]; positivity
  | succ p ih =>
    rw [prefixUnit]
    have h := (ratio_spec k (stage p)).1
    positivity

def pairNat (P : Shelf) (k : Fin 3) (b : Fin 11) (s : Marked) (G : Marked → ℕ)
    (n t c : ℕ) :=
  if n < 26 then
    ∑ j ∈ range (s.base.lit+n+1),
      (aTick P (Event.width k) b ∅ s.base.lit n t j false * G (s.step j n t c 0) +
       aTick P (Event.width k) b ∅ s.base.lit n t j true * G (s.step j n t c 1))
  else 0

def prefixNat (P : Shelf) (k : Fin 3) (q : ℕ) (T : Marked → ℕ) : ℕ → Marked → ℕ
  | 0, s => T s
  | p+1, s =>
    let b := stage p
    planNat s (q-s.base.size) q (ratio k b).1 (ratio k b).2
      (pairNat P k b s (prefixNat P k q T p))

theorem prefix_eq (P : Shelf) (k : Fin 3) (q : ℕ) (T : Marked → ℕ)
    (p : ℕ) (s : Marked) :
    commonPrefix k q (lanes P (2^500) (Event.width k))
      (fun x => (T x : ℚ) / 2^1278) p s =
    (prefixNat P k q T p s : ℚ) / prefixUnit k q p := by
  induction p generalizing s with
  | zero => simp only [commonPrefix,prefixNat,prefixUnit,Nat.cast_pow,Nat.cast_ofNat]
  | succ p ih =>
    let b := stage p
    rw [commonPrefix,prefixNat,prefixUnit]
    unfold ChainRim.pairedStep
    have hr := ratio_spec k b
    rw [hr.2]
    refine plan_eq s (q-s.base.size) q (ratio k b).1 (ratio k b).2
      (2^500 * prefixUnit k q p) (Nat.sub_le ..) hr.1 _ _ ?_
    intro n t c
    unfold pairNat
    split_ifs
    · rw [Nat.cast_sum,Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [ih,aTick_eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,
        add_div,div_mul_div_comm]
    · simp

#print axioms prefixUnit_pos
#print axioms prefix_eq
end FoldFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
