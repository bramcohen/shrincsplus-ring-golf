import Uniform2752LargeFirstTree
import Uniform2752InteriorBandLateForest

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Refresh
open Contacts.EndTree

def liftTip (u : ℕ × ℕ) : Mark := (u.1,u.2)

theorem liftTip_inj : Function.Injective liftTip := by
  rintro ⟨i,x⟩ ⟨j,y⟩ eq
  simpa [liftTip] using eq

theorem lift_branches {h i x : ℕ} {A : Tips} (ha : A ∈ branches h i x) :
    A.image liftTip ∈ Contacts.EndTree.tree i x h := by
  induction h generalizing i x A with
  | zero => simp [branches] at ha
  | succ h ih =>
    rw [branches] at ha
    obtain ⟨⟨L,R⟩,mem,rfl⟩ := mem_image.mp ha
    obtain ⟨l,r⟩ := mem_product.mp mem
    rw [Contacts.EndTree.tree]
    refine mem_image.mpr ⟨(L.image liftTip,R.image liftTip),mem_product.mpr ⟨?_,?_⟩,
      (image_union L R).symm⟩
    · rcases mem_insert.mp l with e|z
      · change L = _ at e
        rw [e,image_singleton]
        exact mem_insert_self _ _
      exact mem_insert_of_mem (by simpa using ih z)
    · rcases mem_insert.mp r with e|z
      · change R = _ at e
        rw [e,image_singleton]
        apply mem_insert.mpr
        left
        simp [liftTip]
      exact mem_insert_of_mem (by simpa using ih z)

theorem lift_complete (w : Contacts.Path) (s : ℕ) {A : Tips} (ha : A ∈ complete w s) :
    A.image liftTip ∈ forest (44-s) (!w.dir s).toNat := by
  by_cases hs : s = 43
  · subst s
    rw [complete,if_pos rfl,mem_singleton] at ha
    subst A
    rw [forest,if_pos (by decide : 44-43=1),image_singleton]
    exact mem_singleton_self _
  rw [complete,if_neg hs] at ha
  rw [forest,if_neg (by omega : 44-s ≠ 1)]
  simpa using lift_branches ha

theorem complete_bill (w : Contacts.Path) (s : ℕ) (p : ℚ) (pos : 0 < p) (small : p ≤ 1) :
    ∑ A ∈ complete w s, p^A.card ≤ Contacts.EndTree.fee (44-s) p := by
  let k : Tips → Term := fun A => A.image liftTip
  have inj : Function.Injective k := by
    intro A B eq
    ext x
    have h : liftTip x ∈ A.image liftTip ↔ liftTip x ∈ B.image liftTip := by rw [show A.image liftTip = B.image liftTip from eq]
    simpa only [mem_image, liftTip_inj.eq_iff,exists_eq_right] using h
  have sub : (complete w s).image k ⊆ forest (44-s) (!w.dir s).toNat := by
    intro A ha
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
    exact lift_complete w s hb
  refine le_trans ?_ (forest_bound p pos small (44-s) (!w.dir s).toNat)
  unfold Contacts.EndTree.bill
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun A _ _ => by positivity))
  rw [sum_image inj.injOn]
  exact sum_le_sum fun A _ => by rw [show (k A).card = A.card from card_image_of_injective A liftTip_inj]

end Refresh

namespace Refresh
open Contacts.EndTree

theorem complete_price {X : Type} [DecidableEq X] (w : Contacts.Path) (s : ℕ)
    (k : ℕ × ℕ → X) (P : X → ℚ) (p : ℚ) (pos : 0 < p) (small : p ≤ 1)
    (inj : ∀ A ∈ complete w s, Set.InjOn k A)
    (cost : ∀ A ∈ complete w s, ∀ u ∈ A, P (k u) ≤ p)
    (nn : ∀ x, 0 ≤ P x) :
    ∑ A ∈ (complete w s).image (fun A => A.image k), ∏ x ∈ A, P x ≤ Contacts.EndTree.fee (44-s) p := by
  refine le_trans ?_ (complete_bill w s p pos small)
  refine le_trans (sum_image_le_of_nonneg (fun A _ => prod_nonneg fun x _ => nn x)) ?_
  apply sum_le_sum
  intro A ha
  rw [prod_image (inj A ha),← prod_const]
  exact prod_le_prod (fun _ _ => nn _) (cost A ha)

end Refresh

#print axioms Refresh.lift_complete
#print axioms Refresh.complete_bill
#print axioms Refresh.complete_price
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
