import Uniform2754IncompletePrefixOccupancy
import Uniform2754IncompletePrefixFootprint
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

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open OrbitLimits
variable {g : ℤ} {f : FrameOf} {p : Tapes (Fin q)} {h : ℕ}

theorem bonus {r : ℚ} (hr : 1 ≤ r) (lo : 4 ≤ q) (hi : q ≤ 28) (start : 0 < t)
    (roots : Many.roots f p t (46-t) g) (pos : 0 < g)
    (time : t+h ≤ 46) (sites : g*size h ≤ 1024)
    (check : t+h < 46 → ResidualCheck q t h (g*size h).toNat) :
    r^((g*size h).toNat - residual q t h (g*size h).toNat) ≤
      ∑ b ∈ (slotsHere g h).powerset,
        OrbitLimits.factor r g h b * Masks.ind (licensed f p t g b) := by
  let s := OrbitLimits.occupied f p t h g
  have sub : s ⊆ slotsHere g h := filter_subset _ _
  have paid : licensed f p t g s := assignSlots pos sites
  have area := requiredArea lo hi start roots pos time sites check
  have le : (g*size h).toNat - residual q t h (g*size h).toNat ≤
      ∑ z ∈ s, slotWeight g h z := by unfold s; omega
  refine le_trans (pow_le_pow_right₀ hr le) ?_
  rw [multiplied]
  have inc : s.powerset ⊆ (slotsHere g h).powerset :=
    fun _ hb => mem_powerset.mpr ((mem_powerset.mp hb).trans sub)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg inc ?_)
  · apply sum_le_sum
    intro b hb
    have ok := shrinkLicense paid (mem_powerset.mp hb)
    simp [Masks.ind,ok]
  intro b _ _
  exact mul_nonneg (factorNN hr _ _ _) (by unfold Masks.ind; split <;> norm_num)

#print axioms bonus
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
