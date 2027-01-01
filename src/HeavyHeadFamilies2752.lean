import HeavyHeadLarge2752
import Uniform2752InteriorBandChoose

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

namespace Menus
open Donor Donor.Codes BandSites
variable {X : Type} [Fintype X] [DecidableEq X]
namespace Book
open Contacts.RootElim
variable (B : Book X)

open Contacts.Sieve Contacts.Sieve.Large.Direct.Late
variable (f : View) {x : X → Arc} {a : X → ℚ} {E : Finset X}

def fullPrice (R : ℚ) (a : X → ℚ) (b : PairKey) :=
  B.mass b * Model.falling R 2048 (B.footprint b).card * ∏ i ∈ B.footprint b, a i

theorem full_nn (R : ℚ) (ha : ∀ i, 1 ≤ a i) (b : PairKey) :
    0 ≤ B.fullPrice R a b := by
  have nn : 0 ≤ Model.falling R 2048 (B.footprint b).card :=
    div_nonneg (prod_nonneg fun _ _ => le_max_right _ _) (by positivity)
  exact mul_nonneg (mul_nonneg (B.scheme.nn (front b)) nn)
    (prod_nonneg fun i _ => zero_le_one.trans (ha i))

structure Family (R : ℚ) (a : X → ℚ) (E D : Finset X) where
  menu : Large.Menu
  group : Finset Arc → Small.Lists X
  key : ∀ S, (Fin (group S).k → Marker) → PairKey
  cover : ∀ b ∈ B.choices, ∃ S ∈ menu.sets, ∃ p ∈ (group S).F, key S p = b
  large : B.Donors f menu (fun S => (group S).donors)
  fixed : ∀ S ∈ menu.sets, ∀ p ∈ (group S).F,
    (B.footprint (key S p) \ E) \ D = (group S).donors
  small : ∀ S ∈ menu.sets, ∀ p ∈ (group S).F,
    (B.footprint (key S p) \ E) ∩ D = (group S).mon p
  charge : ∀ S ∈ menu.sets, ∀ p ∈ (group S).F,
    B.fullPrice R a (key S p) ≤ (group S).scale * ∏ j, Small.weight (group S).G (p j)
  placed : ∀ S ∈ menu.sets, ∀ p ∈ (group S).F, ∃ v : (group S).mon p ↪ Fin (group S).k,
    ∀ j : (group S).mon p,
      f.Located (Small.age (p (v j))) (B.layout.atSite j) (p (v j)).2.val

namespace Family
variable {B f} {D : Finset X} {R : ℚ}

theorem distribute (t : B.Family f R a E D) (w : PairKey → ℚ) (nn : ∀ b, 0 ≤ w b) :
    (∑ b ∈ B.choices, w b) ≤ ∑ S ∈ t.menu.sets, ∑ p ∈ (t.group S).F, w (t.key S p) := by
  let I := t.menu.sets.sigma fun S => (t.group S).F
  let k := fun z : (Σ S, Fin (t.group S).k → Marker) => t.key z.1 z.2
  have sub : B.choices ⊆ I.image k := by
    intro b hb
    obtain ⟨S,hS,p,hp,eq⟩ := t.cover b hb
    exact mem_image.mpr ⟨⟨S,p⟩,mem_sigma.mpr ⟨hS,hp⟩,eq⟩
  have map : ∀ z ∈ I, k z ∈ I.image k := fun z hz => mem_image_of_mem _ hz
  have le : (∑ b ∈ I.image k, w b) ≤ ∑ z ∈ I, w (k z) := by
    rw [← sum_fiberwise_of_maps_to map]
    refine sum_le_sum fun b hb => ?_
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
    exact single_le_sum (f := fun q => w (k q)) (fun _ _ => nn _) (mem_filter.mpr ⟨hz,rfl⟩)
  unfold I at le
  rw [Finset.sum_sigma] at le
  exact (sum_le_sum_of_subset_of_nonneg sub (fun b _ _ => nn b)).trans le
end Family

end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.full_nn
#print axioms MarkerTerms.Menus.Book.Family.distribute
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
