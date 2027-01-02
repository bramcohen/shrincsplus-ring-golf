import HeavySiteEdge2752
import HeavySiteFast2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

namespace Ledger
open _root_.Short2755.Primary.RootGame.Alias29.Contacts
open _root_.Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook.WordTariff.Histories.MarkerTerms.NearArc
open Uniform2752InteriorBandRates
variable (I : Uniform2752InteriorBandRates.Inputs) (s : ℕ) (z : Bool)

open BandSites
variable (L : Layout X) (R : Slot → Root X) (p : Path)

theorem masked (t : Slot) (y : X)
    (mask : ∀ x, (R t).a x =
      if (L.atSite x).role.root = some t then L.donor x else 0)
    (edge : ∀ x, (R t).edge x y ≤ (connection (L.atSite x) (L.atSite y)).delta)
    (src : ∀ x, (L.atSite x).role.root = some t → sends p t (L.atSite x))
    (dst : receives p (L.atSite y)) : Offers L R y t := by
  have mem (x : X) : x ∈ L.model.sitesOf t ↔ (L.atSite x).role.root = some t := by
    exact mem_filter.trans (and_iff_right (mem_univ x))
  constructor
  · intro x hx
    rw [mask,if_neg (mt (mem x).mpr hx)]
  · intro x hx
    rw [mask,if_pos ((mem x).mp hx)]
  intro x hx
  have own := (mem x).mp hx
  exact (mul_le_mul_of_nonneg_right (edge x) (by norm_num : (0:ℚ) ≤ 2048)).trans
    (edge_bound p t _ _ own (src x own) dst)

def target : Sieve.Columns.Target := ⟨p.site,p.dir,p.follows⟩

theorem ready_guard (y : BandSites.Site) (dst : receives p y)
    (g : y.role = .guard) :
    ∃ z : ℤ, 512 ≤ z ∧ z ≤ 1537 ∧
      Geometry.same y.point.val (((target p).pos y.role.date).val + z) := by
  rw [receives,if_pos g] at dst
  obtain ⟨z,lo,hi,h⟩ := dst
  refine ⟨z,by omega,by omega,?_⟩
  unfold Geometry.same
  change (y.point.val : ℤ) % 2049 = (((p.site y.role.date).val : ℤ) + z) % 2049
  exact_mod_cast h
end Ledger

#print axioms Ledger.masked
#print axioms Ledger.ready_guard
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
