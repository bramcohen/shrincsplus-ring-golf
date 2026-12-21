import Uniform2754ChainRadiusProofJointShiftLightSixMenuBound
import Uniform2754ChainRadiusProofJointShiftLightSixSum

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
set_option exponentiation.threshold 1500000
open PhysicalSum.ChainRim
namespace WideFinal
set_option maxHeartbeats 4500000
open Bands.Cohorts.ChainRim.Narrow.Carry (finalCeiling lastLayer)
open Bands.Cohorts.ChainRim.Adjusted.Tight
open PhysicalSum.ChainRim.PackedRow.MenuDP
set_option maxHeartbeats 7500000
set_option maxRecDepth 44000
open PhysicalSum.ChainRim.PackedRow.MenuDP.Shift
open Wide.History2754.Draws
open Wide.History2754.Draws

namespace SmallLane

/-- Only the population q-b is read by emptyFront. -/
def FrontSlice (q : ℕ) (c : Fin (q+1)) :=
  ∀ d : Fin 4, ∀ m : Mask, ∀ r : Fin (c.val+1), emptyFront r.val q d (q-c.val) m 1

theorem front_of_slices {q : ℕ} (front : ∀ c, FrontSlice q c)
    (d : Fin 4) (b : ℕ) (m : Mask) (r : ℕ) (hr : r ≤ q-b) :
    emptyFront r q d b m 1 := by
  have h : emptyFront r q d (q-(q-b)) m 1 :=
    front ⟨q-b,by omega⟩ d m ⟨r,by omega⟩
  unfold emptyFront at h ⊢
  rwa [show q-(q-(q-b)) = q-b by omega] at h

/-- A grouped quote can depend on the due count, mask class and population.
    The ceiling only needs to cover feasible values of the first age count. -/
abbrev GroupTable := ℕ → ℕ → ℕ → GroupPrice

def PriceCover (q : ℕ) (P : Panel) (G : GroupTable) (r f c s : ℕ) :=
  ∀ A : Fin (q-c+1), price q r (q-c) s A.val (G r f c) ≤ P r f c s

theorem rowPrices_of_menu {q : ℕ} {P : Panel} {G : GroupTable} (hq : q ≤ 28)
    (front : ∀ c, FrontSlice q c)
    (live : ∀ d : Fin 4, ∀ m ∈ Bands.first d, ∀ c : ℕ, c+2 ≤ q →
      RoundedMenuBound q 0 (q-c) d m (G 0 (min m.card 2) c))
    (due : ∀ d : Fin 4, ∀ m : Mask, d ∈ m → ∀ r c : ℕ, 1 ≤ r → 2*r ≤ c → c+2 ≤ q →
      RoundedMenuBound q r (q-c) d m (G r (min m.card 2) c))
    (cover : ∀ r f c s : ℕ, 1 ≤ f → f ≤ 2 → 2*r ≤ c → c+2 ≤ q → s+r ≤ c →
      PriceCover q P G r f c s) : RowPrices q P := by
  have empty := front_of_slices front
  have pos (d : Fin 4) (m : Mask) (hm : d ∈ m) : 1 ≤ min m.card 2 :=
    le_min (card_pos.mpr ⟨d,hm⟩) (by decide)
  refine ⟨empty,?_,?_⟩
  · intro d w s m hm hs hw hc
    refine (priceBound28 w (live d m hm w.k hc) (empty d (q-w.k) m 0 (by omega))
      s (by omega) (by omega) hq).trans ?_
    exact cover 0 (min m.card 2) w.k s
      (pos d m (mem_filter.mp (mem_filter.mp hm).1).2) (min_le_right _ _) (by omega) hc (by omega)
      ⟨w.x,by omega⟩
  intro d w s m hm r hr hs hw hc h2
  refine (priceBound28 w (due d m hm r w.k hr h2 hc) (empty d (q-w.k) m r (by omega))
    s hs (by omega) hq).trans ?_
  exact cover r (min m.card 2) w.k s (pos d m hm) (min_le_right _ _) h2 hc hs ⟨w.x,by omega⟩

#print axioms rowPrices_of_menu
end SmallLane
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
