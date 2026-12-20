import Uniform2754IncompleteTerminalMaskWord
import Uniform2754IncompleteTerminalPayBound
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
variable {X Y : Type}

theorem representatives (A : Finset X) (key : X → Y) :
    ∃ D ⊆ A, Set.InjOn key (↑D : Set X) ∧ ∀ a ∈ A, ∃ d ∈ D, key a = key d := by
  let _ : DecidableEq X := Classical.typeDecidableEq _
  let _ : DecidableEq Y := Classical.typeDecidableEq _
  have pick : ∀ y : A.image key, ∃ x ∈ A, key x = y.val :=
    fun y => mem_image.mp y.property
  choose rep hr he using pick
  refine ⟨univ.image rep,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact hr y
  · intro x hx z hz eq
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hz
    exact congrArg rep (Subtype.ext ((he a).symm.trans (eq.trans (he b))))
  intro a ha
  let y : A.image key := ⟨key a,mem_image_of_mem _ ha⟩
  exact ⟨rep y,mem_image_of_mem _ (mem_univ y),(he y).symm⟩

theorem fiberProduct (A : Finset X) (key : X → Y) (f g : X → ℚ) (m n : ℚ)
    (nn : ∀ x ∈ A, 0 ≤ f x) (pos : ∀ x ∈ A, 0 ≤ g x) (hn : 0 ≤ n)
    (same : ∀ x ∈ A, ∀ y ∈ A, key x = key y → f x = f y)
    (outer : ∀ D ⊆ A, Set.InjOn key (↑D : Set X) → ∑ x ∈ D, f x ≤ m)
    (inner : ∀ D ⊆ A, (∀ x ∈ D, ∀ y ∈ D, key x = key y) → ∑ x ∈ D, g x ≤ n) :
    ∑ x ∈ A, f x * g x ≤ m * n := by
  obtain ⟨D,sub,inj,all⟩ := representatives A key
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (outer D sub inj) hn)
  rw [sum_mul]
  apply chargeCover A D _ _ (fun x y => key x = key y)
    (fun x hx => mul_nonneg (nn x hx) (pos x hx)) all
  intro y hy V hv h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (inner V hv (fun a ha b hb => (h a ha).trans (h b hb).symm)) (nn y (sub hy)))
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  rw [same x (hv hx) y (sub hy) (h x hx)]

#print axioms representatives
#print axioms fiberProduct
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
