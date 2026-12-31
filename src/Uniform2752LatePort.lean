import LateDirectSixBound
import Uniform2754ChainPrefixProofTrace3U16Total
import Uniform2754ChainPrefixProofTrace3U32Total
import Uniform2754ChainPrefixProofTrace3U64Total
import Uniform2754ChainPrefixProofRollFour
import Uniform2754ChainPrefixProofSimple4U32Total
import Uniform2754ChainPrefixProofSimple4U64Total
import Uniform2754ChainPrefixProofMiddle5U16Total
import Uniform2754ChainPrefixProofLeanOnly5U32QuickTotal
import Uniform2754ChainPrefixProofLeanOnly5U64QuickTotal
import Uniform2754ChainPrefixProofLeanOnly6U16QuickTotal
import Uniform2754ChainPrefixProofLeanOnly6U32QuickTotal
import Uniform2754ChainPrefixProofLeanOnly6U64QuickTotal
import LateDirectChecked
import Uniform2754ChainLateProofDpWeightedClose
import Uniform2754ChainLateProofDpIncompleteClosed
import Uniform2752LocalFourHM1Caps

/-!
# The 2752 late bound from the twelve low-load suppliers

Port of `docs/reduction/LatePort2752.md` (the late input of EndToEnd2752 §3).

* `lowTicks2752`: finite dispatch over loads 3..6 and the three widths; each case is a total lemma
  at bits = 16 against `Six.ticks`.
* `lo2752`: the same against `directTicks`, through `Six.early`.
* `lateDirect2752`: `pooled direct ≤ 723609753` (`Six.weighted`).
* `lateBatched2752`: `Edge.late * 10^6 ≤ batchedTargets.late` (`weightedLate` with
  `weightedIncompleteClosed`).
* `lateSum2752`: `lateSum ≤ 1144` (`batched_late_le_cap`), the Fold input with L = 1144.

Neither `Uniform2753Early`, `Uniform2753ThroughSix` nor `Uniform2753Tail` is imported.
-/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset
namespace Late.Rows.Six
open PooledRows Ordered.Census

theorem lowTicks2752 (k : Fin 3) (i : Fin 28)
    (lo : 3 ≤ i.val + 1) (hi : i.val + 1 ≤ 6) :
    (∑ p, PooledRows.charge k i p) ≤ (ticks k i : ℚ) := by
  have loads : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
    have h : i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
    rcases h with h | h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
  have widths : k = 0 ∨ k = 1 ∨ k = 2 := by
    have h : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
    rcases h with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  rcases loads with rfl | rfl | rfl | rfl <;>
    rcases widths with rfl | rfl | rfl
  · rw [show ticks 0 2 = 78 by decide +kernel, Nat.cast_ofNat]
    exact totalTrace3U16 16
  · rw [show ticks 1 2 = 6 by decide +kernel, Nat.cast_ofNat]
    exact totalTrace3U32 16
  · rw [show ticks 2 2 = 1 by decide +kernel, Nat.cast_one]
    exact totalTrace3U64 16
  · rw [show ticks 0 3 = 745299 by decide +kernel, Nat.cast_ofNat]
    exact totalRoll4U16 16
  · rw [show ticks 1 3 = 39544 by decide +kernel, Nat.cast_ofNat]
    exact totalSimple4U32 16
  · rw [show ticks 2 3 = 320 by decide +kernel, Nat.cast_ofNat]
    exact totalSimple4U64 16
  · rw [show ticks 0 4 = 3870819 by decide +kernel, Nat.cast_ofNat]
    exact totalMiddle5U16 16
  · rw [show ticks 1 4 = 596996 by decide +kernel, Nat.cast_ofNat]
    exact totalLeanOnly5U32 16
  · rw [show ticks 2 4 = 8515 by decide +kernel, Nat.cast_ofNat]
    exact totalLeanOnly5U64 16
  · rw [show ticks 0 5 = 8189112 by decide +kernel, Nat.cast_ofNat]
    exact totalRollSix 16
  · rw [show ticks 1 5 = 2774833 by decide +kernel, Nat.cast_ofNat]
    exact totalLeanOnly6U32 16
  · rw [show ticks 2 5 = 109062 by decide +kernel, Nat.cast_ofNat]
    exact totalLeanOnly6U64 16

theorem lo2752 (k : Fin 3) (i : Fin 28)
    (lo : 3 ≤ i.val + 1) (hi : i.val + 1 ≤ 6) :
    (∑ p, PooledRows.charge k i p) ≤ (directTicks k i : ℚ) := by
  rw [early k i hi]
  exact lowTicks2752 k i lo hi

#print axioms lowTicks2752
#print axioms lo2752
end Late.Rows.Six

theorem lateDirect2752 : Late.Rows.pooled Late.direct ≤ 723609753 :=
  Late.Rows.Six.weighted Late.Rows.Six.lo2752

theorem lateBatched2752 : Edge.late * 10^6 ≤ batchedTargets.late :=
  Late.Rows.weightedLate lateDirect2752 Late.Rows.weightedIncompleteClosed

theorem lateSum2752 : lateSum ≤ 1144 := by
  have cap : batchedTargets.late ≤ 1144 := by
    change (1199570944 : ℚ) / 2^20 ≤ 1144
    exact batched_late_le_cap
  exact lateBatched2752.trans cap

#print axioms lateDirect2752
#print axioms lateBatched2752
#print axioms lateSum2752
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
