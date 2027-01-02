import SourceBatch2752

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
open RetainBatch2752 (Batch value expand)

/-! SourceLean2752.md, Pool the three widths after stage two. -/

theorem tick_shared (u v : ℕ) (b : Fin 11) (hb : 2 ≤ b.val) :
    aTick shelf u b = aTick shelf v b := by
  have h₀ : b ≠ 0 := by omega
  have h₁ : b ≠ 1 := by omega
  funext m k n t j z
  simp only [aTick,shelf,if_neg h₀,if_neg h₁]

theorem terminal_shared (k : Fin 3) (q : ℕ) (d : Fin 4) :
    terminalNat shelf HistU16B8N1.catalogue (Event.width k) q d =
    terminalNat shelf HistU16B8N1.catalogue (Event.width 0) q d := by
  funext s
  simp only [terminalNat,billNat,frontPeak,tick_shared (Event.width k) (Event.width 0) 7
    (by decide)]

theorem suffix_shared (k : Fin 3) (q : ℕ) (T : Marked → ℕ) (p : ℕ) (hp : p ≤ 4) :
    prefixNat shelf k q T p = prefixNat shelf 0 q T p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have h : 3 ≤ (stage p).val := by unfold stage; omega
    have hr : ratio k (stage p) = ratio 0 (stage p) := by
      simp only [ratio,if_neg (show (stage p).val ≠ 0 by omega),
        if_neg (show ¬ (stage p).val ≤ 2 by omega)]
    have ha := tick_shared (Event.width k) (Event.width 0) (stage p) (by omega)
    funext s
    rw [prefixNat,prefixNat]
    simp only [hr,pairNat,ha,ih (by omega)]

def startThree (k : Fin 3) (q : ℕ) : Batch Marked :=
  let f := fun p xs => RetainBatch2752.radix stateCode 23
    (expand (scatter shelf k q (stage p)) xs)
  f 4 (f 5 (f 6 (seeds k q)))

theorem lastFour (k : Fin 3) (q : ℕ) (d : Fin 4) :
    value (prefixNat shelf 0 q
      (terminalNat shelf HistU16B8N1.catalogue (Event.width 0) q d) 4) (startThree k q) =
      rootNat k q d := by
  rw [← suffix_shared k q _ 4 (by decide),← terminal_shared k q d,← move_eq]
  exact shared_eq k q d

#print axioms tick_shared
#print axioms terminal_shared
#print axioms suffix_shared
#print axioms lastFour
end FoldFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
