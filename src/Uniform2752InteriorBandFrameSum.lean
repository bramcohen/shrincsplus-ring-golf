import Uniform2752InteriorBandFrame
import Uniform2752InteriorBandRemnant
import Uniform2752InteriorBandLayout
import Uniform2752InteriorBandPayment
import Uniform2752InteriorBandDirect

/-! Sum actual model edges over just the contributing sites. The
minimality condition passes to that subset of the first monomial. -/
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

structure Represents (f : Frame) (L : Layout ι) (x : ι → Arc) (S : Finset ι) : Prop where
  showsSite : ∀ i ∈ S, f.Shows (L.atSite i) (x i)
  distinct : Set.InjOn x S
  minimal : Minimal (S.image x)

theorem Represents.bound (h : f.Represents L x S) (dest : f.Allowed (L.atSite y))
    (g : Arc → ℚ) (cap : ℚ) (cap0 : 0 ≤ cap)
    (value : ∀ i ∈ S, excess (L.atSite i) (L.atSite y) ≠ 0 →
      excess (L.atSite i) (L.atSite y) / a i = g (x i))
    (table : ∀ T ⊆ S.image x, Minimal T →
      (∀ j ∈ T, Hit (f.offset (L.atSite y)) (f.residue (L.atSite y)) j) →
      10 ≤ f.offset (L.atSite y) →
      (f.offset (L.atSite y) = 10 → 1536 ≤ f.residue (L.atSite y) ∧ f.residue (L.atSite y) ≤ 2048) →
      ∑ j ∈ T, g j ≤ cap) :
    ∑ i ∈ S, L.model.reduced a y (some i) ≤ cap / L.model.B := by
  let T := S.filter fun i => excess (L.atSite i) (L.atSite y) ≠ 0
  have sub : T ⊆ S := filter_subset _ _
  have inc := image_mono (f := x) sub
  have eq : ∑ i ∈ S, L.model.reduced a y (some i) = (∑ j ∈ T.image x, g j) / L.model.B := by
    rw [sum_image (h.distinct.mono (show (T : Set ι) ⊆ S from sub)),sum_div]
    have cut : ∑ i ∈ T, L.model.reduced a y (some i) =
        ∑ i ∈ S, L.model.reduced a y (some i) := by
      apply sum_subset sub
      intro i hi out
      have zero : excess (L.atSite i) (L.atSite y) = 0 :=
        not_ne_iff.mp (fun nz => out (mem_filter.mpr ⟨hi,nz⟩))
      change excess (L.atSite i) (L.atSite y) / L.model.B / a i = 0
      rw [zero,zero_div,zero_div]
    rw [← cut]
    refine sum_congr rfl fun i hi => ?_
    change excess (L.atSite i) (L.atSite y) / L.model.B / a i = _
    rw [← value i (sub hi) (mem_filter.mp hi).2,div_right_comm]
  rw [eq]
  apply div_le_div_of_nonneg_right _ (by change (0:ℚ) ≤ 2048;norm_num)
  by_cases ne : T.Nonempty
  · obtain ⟨i,hi⟩ := ne
    refine table _ inc (h.minimal.subset inc) ?_
      ((h.showsSite i (sub hi)).edge (mem_filter.mp hi).2).1 dest.range
    intro j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    exact ((h.showsSite k (sub hk)).edge (mem_filter.mp hk).2).2.1
  simpa [not_nonempty_iff_eq_empty.mp ne] using cap0

#print axioms Represents.bound
end Frame
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
