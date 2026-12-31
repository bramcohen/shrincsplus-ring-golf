import Uniform2754ChainOrderedProofNativeGroup
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

open Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource.Return.OrbitBill
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
namespace Census
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


open Reentry.Uniform2754.HighSource
open Reentry.Paired Reentry.Paired.Forest

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest (LivePacket atTime free live)
set_option autoImplicit false

variable {K : Type} [DecidableEq K]
def sameOffer (j : ℕ) (tag : Paired.Status → K) (a : Offer) :=
  (tag a.1, atTime (j+1) a.1, a.2)
def cheap (j : ℕ) (tag : Paired.Status → K) :=
  (menuAt j).filter fun a =>
    ∀ b ∈ menuAt j, sameOffer j tag b = sameOffer j tag a → charge a ≤ charge b
def reducedPeak (k : Fin 3) (j s m : ℕ) (tag : Paired.Status → K)
    (r : K) (f : Rates → ℚ) :=
  let S : Finset ℚ := ((cheap j tag).filter fun a : Offer => tag a.1 = r).image
    (fun a : Offer => f (menuRate k j s m a) / charge a)
  (insert 0 S).max' (insert_nonempty ..)

theorem cheapest (j : ℕ) (tag : Paired.Status → K) (a : Offer)
    (ha : a ∈ menuAt j) :
    ∃ b ∈ cheap j tag, sameOffer j tag b = sameOffer j tag a ∧ charge b ≤ charge a := by
  let S := (menuAt j).filter fun b => sameOffer j tag b = sameOffer j tag a
  have mem : a ∈ S := mem_filter.mpr ⟨ha, rfl⟩
  obtain ⟨b, hb, best⟩ := exists_min_image S charge ⟨a, mem⟩
  obtain ⟨menu, eq⟩ := mem_filter.mp hb
  refine ⟨b, mem_filter.mpr ⟨menu, ?_⟩, eq, best a mem⟩
  intro c hc same
  exact best c (mem_filter.mpr ⟨hc, same.trans eq⟩)

theorem peak_eq (k : Fin 3) (j s m : ℕ) (tag : Paired.Status → K)
    (r : K) (f : Rates → ℚ) (pos : ∀ a ∈ menuAt j, 0 < charge a) :
    peak k j s m tag r f = reducedPeak k j s m tag r f := by
  have zero : 0 ≤ reducedPeak k j s m tag r f := by
    unfold reducedPeak
    exact Finset.le_max' _ _ (mem_insert_self ..)
  apply le_antisymm
  · unfold peak
    apply Finset.max'_le
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact zero
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
    obtain ⟨ma, ta⟩ := mem_filter.mp ha
    by_cases neg : f (menuRate k j s m a) ≤ 0
    · exact (div_nonpos_of_nonpos_of_nonneg neg (pos a ma).le).trans zero
    obtain ⟨b, hb, same, le⟩ := cheapest j tag a ma
    have mb := (mem_filter.mp hb).1
    simp only [sameOffer, Prod.mk.injEq] at same
    have rate : menuRate k j s m b = menuRate k j s m a := by
      simp only [menuRate, same.2.1, same.2.2]
    refine le_trans (div_le_div_of_nonneg_left ((lt_of_not_ge neg).le) (pos b mb) le) ?_
    rw [← rate]
    unfold reducedPeak
    apply Finset.le_max'
    exact mem_insert_of_mem (mem_image.mpr
      ⟨b, mem_filter.mpr ⟨hb, same.1.trans ta⟩, rfl⟩)
  · unfold reducedPeak
    apply Finset.max'_le
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact peakPos k j s m tag r f
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
    obtain ⟨ca, ta⟩ := mem_filter.mp ha
    unfold peak
    apply Finset.le_max'
    exact mem_insert_of_mem (mem_image.mpr
      ⟨a, mem_filter.mpr ⟨(mem_filter.mp ca).1, ta⟩, rfl⟩)

theorem menu_pos (j : ℕ) (a : Offer) (ha : a ∈ menuAt j) : 0 < charge a := by
  unfold charge
  apply Nat.cast_pos.mpr
  unfold menuAt at ha
  rcases mem_insert.mp ha with rfl | ha
  · exact Nat.zero_lt_one
  rcases mem_insert.mp ha with rfl | ha
  · exact Nat.zero_lt_one
  obtain ⟨⟨t, ⟨rad, mark⟩, dist⟩, hv, rfl⟩ := mem_image.mp ha
  have hr := (mem_product.mp (mem_product.mp (mem_product.mp
    (mem_filter.mp hv).1).2).1).1
  simp only [mem_insert, mem_singleton] at hr
  simp only [Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit, prepaid]
  split <;> omega

def reducedCeiling (k : Fin 3) (j s m : ℕ) (tag : Paired.Status → K) (r : K) : Rates :=
  let h := reducedPeak k j s m tag r
  ⟨h Rates.selected, h Rates.joins, h Rates.away, h (fun a => a.away*a.fresh) / h Rates.away⟩

theorem ceiling_eq (k : Fin 3) (j s m : ℕ) (tag : Paired.Status → K) (r : K) :
    ceilingRates k j s m tag r = reducedCeiling k j s m tag r := by
  have eq (f : Rates → ℚ) := peak_eq k j s m tag r f (menu_pos j)
  simp only [ceilingRates, reducedCeiling, eq]

#print axioms cheapest
#print axioms peak_eq
#print axioms menu_pos
#print axioms ceiling_eq
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
