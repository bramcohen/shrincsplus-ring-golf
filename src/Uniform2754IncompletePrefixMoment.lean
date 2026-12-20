import Uniform2754IncompletePrefixSum
import Uniform2754IncompleteExtension
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

namespace Stem

structure Ledger (q : ℕ) where
  count : ℕ
  mass : Fin count → ℚ
  rate : Fin count → Fin q → ℚ
  nn : ∀ x, 0 ≤ mass x
  floor : ∀ x i, 1/2048 ≤ rate x i

namespace Ledger
variable (D : Ledger q)

def moment (m : ℕ) := ∑ x, D.mass x * orderedCost univ (D.rate x) m

theorem rateNN (x : Fin D.count) (i : Fin q) : 0 ≤ D.rate x i :=
  le_trans (by norm_num) (D.floor x i)

theorem momentNN (m : ℕ) : 0 ≤ D.moment m := by
  unfold moment orderedCost subsetCost
  exact sum_nonneg fun x _ => mul_nonneg (D.nn x) (mul_nonneg (by positivity)
    (sum_nonneg fun _ _ => prod_nonneg fun i _ => D.rateNN x i))

theorem extend {m : ℕ} (le : m ≤ q) :
    ((q-m : ℕ) : ℚ)/2048 * D.moment m ≤ D.moment (m+1) :=
  stopped_extension univ D.mass (fun x _ => D.nn x) D.rate (fun x _ => D.floor x) m le

theorem vanish {m : ℕ} (large : q < m) : D.moment m = 0 := by
  have e : (univ : Finset (Fin q)).powersetCard m = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro s hs
    have hi := card_le_card (mem_powersetCard.mp hs).1
    rw [(mem_powersetCard.mp hs).2,card_univ,Fintype.card_fin] at hi
    omega
  simp [moment,orderedCost,subsetCost,e]

#print axioms extend
#print axioms vanish
end Ledger
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
