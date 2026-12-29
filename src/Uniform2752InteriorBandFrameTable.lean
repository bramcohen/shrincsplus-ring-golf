import Uniform2752InteriorBandFrameSum

/-! Both direct terms in the first-root payment now use the
actual oriented excess divided by the model denominator. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

open BandSites RootElim
noncomputable section
namespace Frame

variable {ι : Type} [Fintype ι] {f : Frame} {L : Layout ι} {x : ι → Arc}
  {S : Finset ι} {a : ι → ℚ} {y : ι}

theorem direct_nonneg (n : ℕ) : 0 ≤ direct n := by
  unfold direct
  split <;> norm_num

theorem triple_nonneg (n : ℕ) : 0 ≤ tripleDirect n := by
  unfold tripleDirect
  split <;> norm_num

theorem Represents.discounted (h : f.Represents L x S) (dest : f.Allowed (L.atSite y))
    (sub : S.image x ⊆ donors) (discount : ∀ i ∈ S, a i = surcharge (x i)) :
    ∑ i ∈ S, L.model.reduced a y (some i) ≤ direct (f.offset (L.atSite y)) / L.model.B := by
  refine h.bound dest (price (f.offset (L.atSite y))) _ (direct_nonneg _) ?_ ?_
  · intro i hi nz
    rw [((h.showsSite i hi).edge nz).2.2,discount i hi,price]
  exact fun _ inc m hit hn range => direct_sum m (inc.trans sub) hit hn range

theorem Represents.triple (h : f.Represents L x S) (dest : f.Allowed (L.atSite y))
    (sub : S.image x ⊆ Direct.early) :
    ∑ i ∈ S, L.model.reduced (fun _ => 1) y (some i) ≤
      tripleDirect (f.offset (L.atSite y)) / L.model.B := by
  refine h.bound dest (fun z => raw (f.offset (L.atSite y)) z) _ (triple_nonneg _) ?_ ?_
  · intro i hi nz
    rw [div_one]
    exact ((h.showsSite i hi).edge nz).2.2
  exact fun _ inc m hit hn range => triple_sum m (inc.trans sub) hit hn range

#print axioms Represents.discounted
#print axioms Represents.triple
end Frame
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
