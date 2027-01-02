import Uniform2752LargeFirstReadDirectPair
import Uniform2752LargeFirstReadPointMenu
import Uniform2752InteriorBandActualBound
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

namespace Board

theorem menu_transfer {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (u v : Y) (ne : u ≠ v) (f : X → Y) (inj : Function.Injective f)
    (sep : ∀ x, f x ≠ u ∧ f x ≠ v) (F : Finset (Finset X)) (g : Finset X → ℚ)
    (P a : Y → ℚ) (H : ℚ) (hn : 0 ≤ H) (ha : ∀ i, 0 ≤ a i)
    (both : P u + P v ≤ H) (left : P u ≤ H * a u) (right : P v ≤ H * a v)
    (all : P u + P v + ∑ m ∈ F, g m ≤ H)
    (sub : ∀ J : Finset X, J.Nonempty → (∃ m ∈ F, J ⊆ m) →
      (∑ m ∈ F.filter (fun m => J ⊆ m), g m) ≤ H * ∏ x ∈ J, a (f x))
    (R : Finset Y) :
    (if R ⊆ {u} then P u else 0) + (if R ⊆ {v} then P v else 0) +
      (∑ m ∈ F, if R ⊆ m.image f then g m else 0) ≤ H * ∏ y ∈ R, a y := by
  by_cases empty : R = ∅
  · simpa [empty] using all
  by_cases hit : ∃ m ∈ F, R ⊆ m.image f
  · obtain ⟨m,hm,hr⟩ := hit
    let J := m.filter fun x => f x ∈ R
    have eq : J.image f = R := by
      ext y
      constructor
      · rintro hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        exact (mem_filter.mp hx).2
      · intro hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp (hr hy)
        exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hy⟩,rfl⟩
    have hJ : J.Nonempty := nonempty_iff_ne_empty.mpr fun z => empty (by rw [← eq,z,image_empty])
    obtain ⟨x,hx⟩ := (show ∃ x, x ∈ J from hJ)
    have fx : f x ∈ R := (mem_filter.mp hx).2
    have iffsub (n : Finset X) : R ⊆ n.image f ↔ J ⊆ n := by
      rw [← eq]
      exact image_subset_image_iff inj
    rw [if_neg (fun h => (sep x).1 (mem_singleton.mp (h fx))),
      if_neg (fun h => (sep x).2 (mem_singleton.mp (h fx))),zero_add,zero_add]
    simp only [iffsub]
    rw [← sum_filter]
    have bound := sub J hJ ⟨m,hm,filter_subset _ _⟩
    have prod_eq : (∏ y ∈ R, a y) = ∏ z ∈ J, a (f z) := by
      rw [← eq,prod_image inj.injOn]
    rwa [prod_eq]
  have miss (m) (hm : m ∈ F) : ¬ R ⊆ m.image f := fun h => hit ⟨m,hm,h⟩
  rw [sum_eq_zero (fun m hm => if_neg (miss m hm)),add_zero]
  exact direct_pair u v ne P a H hn ha both left right R

end Board
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open Uniform2752InteriorBandTariff Donor Contacts.Sieve Contacts.Sieve.Columns.Fanout
namespace Board

def cellPoint (w : Path) (s : ℕ) (k : Key) := tipKey w s (k.1.val,k.2.val)

theorem cellPoint_injective (w : Path) (s : ℕ) : Function.Injective (cellPoint w s) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ eq
  have same : s+2+i.val = s+2+j.val := congrArg Prod.fst eq
  obtain rfl := Fin.ext (Nat.add_left_cancel same)
  have hit : markerSite w s i.val x.val = markerSite w s i.val y.val := congrArg Prod.snd eq
  have m : x.val ≡ y.val [MOD 2049] :=
    Nat.ModEq.add_left_cancel' (outerChild w s * 2^i.val + 1024) hit
  unfold Nat.ModEq at m
  rw [Nat.mod_eq_of_lt (by omega : x.val < 2049),Nat.mod_eq_of_lt (by omega : y.val < 2049)] at m
  rw [Fin.ext m]

theorem cellPoint_sep (w : Path) (s : ℕ) (k : Key) :
    cellPoint w s k ≠ (s,siteD w s) ∧ cellPoint w s k ≠ (s+1,siteO w s) := by
  simp only [cellPoint,tipKey,ne_eq,Prod.mk.injEq]
  omega

theorem shape_size (J : Finset Key) : (∑ i, Later.shape id J i) = J.card := by
  have h := sum_fiberwise_of_maps_to (s := J)
    (fun x _ => mem_univ (kind x)) (fun _ => (1 : ℕ))
  simpa [Later.shape,Later.counts,Later.part] using h

end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
