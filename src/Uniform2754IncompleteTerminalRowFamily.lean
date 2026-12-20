import Uniform2754IncompleteTerminalFiberProduct
import Uniform2754IncompleteTerminalRowFold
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
open _root_.Uniform2754.IncompleteRows (Roots)
variable {R : Roots} {B a w q : ℕ} {rho : ℕ → ℚ≥0} {X : Type}

def rolesAt (H : Finset (Fin n)) (e : Shape n) := fun i : H => e.2 i.val

theorem rowFamily (ok : Rates R) (ha : a ≤ 8) (lo : 36 ≤ B) (hw : B ≤ w)
    (stop : w+4 ≤ 44) (cost : Enough rho) (bs : List Bool) (M : ℕ)
    (H U : Finset (Fin n)) (hr : 0 < (H ∩ U).card → 2 ≤ q ∧ q ≤ 28)
    (E : X → Shape n) (A : Finset X) (g : X → ℚ) (L : ℚ)
    (pos : ∀ x ∈ A, 0 ≤ g x) (nn : 0 ≤ L)
    (cov : ∀ x ∈ A, coveredRows B bs w U (E x) (failedSlots M) H)
    (rest : ∀ D ⊆ A, (∀ x ∈ D, ∀ y ∈ D, rolesAt H (E x) = rolesAt H (E y)) →
      ∑ x ∈ D, g x ≤ L) :
    ∑ x ∈ A, rowFee (rates R a q 0) H U (E x) * g x ≤
      (factor H.card (H ∩ U).card *
        (_root_.Uniform2754.IncompleteEndFold.repair rho (rates R a q 0) 28 (w-B) M
          H.card (H ∩ U).card : ℚ)) * L := by
  apply fiberProduct A (fun x => rolesAt H (E x)) _ g _ L
    (fun _ _ => rowFeeNN ..) pos nn _ _ rest
  · intro x _ y _ eq
    apply prod_congr rfl
    intro i hi
    rw [show (E x).2 i = (E y).2 i from congrFun eq ⟨i,hi⟩]
  intro D sub inj
  apply rowFold ok ha lo hw stop cost bs M H U hr E D _ (fun x hx => cov x (sub hx))
  intro x hx y hy eq
  exact inj hx hy (funext (fun i => eq i.val i.property))

#print axioms rowFamily
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
