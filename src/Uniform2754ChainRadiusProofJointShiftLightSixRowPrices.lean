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

/-- Check the two possible incoming flags only for masks containing d.
    A nonzero lane weight requires two slots per due element. -/
def FrontSlice (q : ℕ) (c : Fin (q+1)) :=
  ∀ d : Fin 4, ∀ m : Mask, d ∈ m → ∀ i : Bool,
    2*(Partial.due i d m).card ≤ c.val →
      emptyFront (Partial.due i d m).card q d (q-c.val) m (min (q-c.val) 1)

theorem front_of_slices {q : ℕ} (front : ∀ c, FrontSlice q c)
    (d : Fin 4) (b : ℕ) (m : Mask) (hm : d ∈ m) (i : Bool)
    (hb : b ≤ q) (hr : 2*(Partial.due i d m).card ≤ q-b) :
    emptyFront (Partial.due i d m).card q d b m (min b 1) := by
  have h : emptyFront (Partial.due i d m).card q d (q-(q-b)) m (min (q-(q-b)) 1) :=
    front ⟨q-b,by omega⟩ d m hm i hr
  rwa [show q-(q-b) = b by omega] at h

/-- A grouped quote can depend on the due count, mask class and population.
    The ceiling only needs to cover feasible values of the first age count. -/
abbrev GroupTable := ℕ → ℕ → ℕ → GroupPrice

def PriceCover (q : ℕ) (P : Panel) (G : GroupTable) (r f c s : ℕ) :=
  ∀ A : Fin (q-c+1), price q r (q-c) s A.val (G r f c) ≤ P r f c s

/-- L is the largest discarded degree. Use zero for a panel that
    charges the last positive-budget row. -/
def FrontSliceFrom (L q : ℕ) (c : Fin (q+1)) :=
  ∀ d : Fin 4, ∀ m : Mask, d ∈ m → ∀ i : Bool,
    2*(Partial.due i d m).card ≤ c.val →
      emptyFront (Partial.due i d m).card q d (q-c.val) m (min (q-c.val) L)

theorem front_from_slices {L q : ℕ} (front : ∀ c, FrontSliceFrom L q c)
    (d : Fin 4) (b : ℕ) (m : Mask) (hm : d ∈ m) (i : Bool)
    (hb : b ≤ q) (hr : 2*(Partial.due i d m).card ≤ q-b) :
    emptyFront (Partial.due i d m).card q d b m (min b L) := by
  have h : emptyFront (Partial.due i d m).card q d (q-(q-b)) m (min (q-(q-b)) L) :=
    front ⟨q-b,by omega⟩ d m hm i hr
  rwa [show q-(q-b) = b by omega] at h

def PriceCoverFrom (L q : ℕ) (P : Panel) (G : GroupTable) (r f c s : ℕ) :=
  ∀ A : Fin (q-c+1), priceFrom L q r (q-c) s A.val (G r f c) ≤ P r f c s

theorem rowPricesFrom {L q : ℕ} {P : Panel} {G : GroupTable} (hq : q ≤ 28)
    (front : ∀ c, FrontSliceFrom L q c)
    (live : ∀ d : Fin 4, ∀ m ∈ Bands.first d, ∀ c : ℕ, c+(L+1) ≤ q →
      RoundedMenuFrom (L+1) q 0 (q-c) d m (G 0 (min m.card 2) c))
    (due : ∀ d : Fin 4, ∀ m : Mask, d ∈ m → ∀ r c : ℕ,
      (∃ i, (Partial.due i d m).card = r) → 1 ≤ r → 2*r ≤ c → c+(L+1) ≤ q →
      RoundedMenuFrom (L+1) q r (q-c) d m (G r (min m.card 2) c))
    (cover : ∀ r f c s : ℕ, r ≤ 4 → 1 ≤ f → f ≤ 2 → 2*r ≤ c → c+(L+1) ≤ q → s+r ≤ c →
      PriceCoverFrom L q P G r f c s) : RowPricesAt (L+1) q P := by
  have empty := front_from_slices front
  have pos (d : Fin 4) (m : Mask) (hm : d ∈ m) : 1 ≤ min m.card 2 :=
    le_min (card_pos.mpr ⟨d,hm⟩) (by decide)
  refine ⟨?_,?_,?_⟩
  · intro d b m hm i hb low hr
    have h := empty d b m hm i hb hr
    rwa [min_eq_left (show b ≤ L by omega)] at h
  · intro d w s m hm hs hw hc
    have dm : d ∈ m := (mem_filter.mp (mem_filter.mp hm).1).2
    have first : Partial.due false d m = ∅ := (mem_filter.mp hm).2
    have fe := empty d (q-w.k) m dm false (Nat.sub_le _ _) (by rw [first,card_empty]; omega)
    rw [first,card_empty,min_eq_right (show L ≤ q-w.k by omega)] at fe
    refine (priceFromBound (L := L) w (live d m hm w.k hc) fe
      s (by omega) (by omega) hq).trans ?_
    exact cover 0 (min m.card 2) w.k s
      (by decide) (pos d m dm) (min_le_right _ _) (by omega) hc (by omega)
      ⟨w.x,by omega⟩
  intro d w s m hm r reach hr hs hw hc h2
  obtain ⟨i,hi⟩ := reach
  have fe := empty d (q-w.k) m hm i (Nat.sub_le _ _) (by omega)
  rw [hi,min_eq_right (show L ≤ q-w.k by omega)] at fe
  have four : r ≤ 4 := by
    rw [← hi]
    simpa using card_le_univ (Partial.due i d m)
  refine (priceFromBound (L := L) w (due d m hm r w.k ⟨i,hi⟩ hr h2 hc) fe
    s hs (by omega) hq).trans ?_
  exact cover r (min m.card 2) w.k s four (pos d m hm) (min_le_right _ _) h2 hc hs ⟨w.x,by omega⟩

#print axioms rowPricesFrom

theorem rowPrices_of_menu {q : ℕ} {P : Panel} {G : GroupTable} (hq : q ≤ 28)
    (front : ∀ c, FrontSlice q c)
    (live : ∀ d : Fin 4, ∀ m ∈ Bands.first d, ∀ c : ℕ, c+2 ≤ q →
      RoundedMenuBound q 0 (q-c) d m (G 0 (min m.card 2) c))
    (due : ∀ d : Fin 4, ∀ m : Mask, d ∈ m → ∀ r c : ℕ,
      (∃ i, (Partial.due i d m).card = r) → 1 ≤ r → 2*r ≤ c → c+2 ≤ q →
      RoundedMenuBound q r (q-c) d m (G r (min m.card 2) c))
    (cover : ∀ r f c s : ℕ, r ≤ 4 → 1 ≤ f → f ≤ 2 → 2*r ≤ c → c+2 ≤ q → s+r ≤ c →
      PriceCover q P G r f c s) : RowPrices q P := by
  have rows := rowPricesFrom (L := 1) (P := P) (G := G) hq front live due cover
  refine ⟨?_,rows.live,rows.due⟩
  intro d b m dm i hb low
  exact rows.front d b m dm i hb (by omega)

#print axioms rowPrices_of_menu
end SmallLane
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
