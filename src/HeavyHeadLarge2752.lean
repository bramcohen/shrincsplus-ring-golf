import HeavyHeadErase2752
import HeavyHeadSmall2752
import Uniform2752InteriorBandLists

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

structure Donors (d : Large.Menu) (m : Finset Arc → Finset X) : Prop where
  sites : ∀ S ∈ d.sets, ∃ v : Fin (d.count S) ≃ m S, ∀ j,
    let z := d.arc S j
    f.Located (View.liftAge (Large.age z)) (B.layout.atSite (v j)) z.2.val

theorem large_pay (ha : ∀ i, 1 ≤ a i) (h : B.Images f false x a E)
    (d : Large.Menu) (m : Finset Arc → Finset X) (sites : B.Donors f d m)
    (K : Finset X) (P : Finset Arc → ℚ) (nn : ∀ S ∈ d.sets, 0 ≤ P S)
    (F : Finset Arc → (Fin K.card → Fin 3) → ℚ) (maxima : View.Maxima d P F) :
    (∑ S ∈ d.sets, (Head.model B.principal).residual a (m S) K * P S) ≤
      View.eraseBill d F * ∏ y ∈ K, B.unitInterior f y := by
  let u : Fin K.card ≃ K := (Fintype.equivFinOfCardEq (Fintype.card_coe K)).symm
  let b := fun i => B.layout.atSite (u i)
  have le := f.erase b (fun i => h.ok (u i)) d P F maxima
  have eq : (∏ i, f.allowance (b i)) = ∏ y ∈ K, B.unitInterior f y := by
    rw [← prod_attach K]
    exact Fintype.prod_equiv u _ (fun y : K => B.unitInterior f y) (fun _ => rfl)
  rw [eq,d.expand] at le
  refine le_trans (sum_le_sum fun S hS => ?_) le
  obtain ⟨v,hv⟩ := sites.sites S hS
  rw [Model.residual_eq _ _ u v,sum_mul]
  refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_right
    (prod_le_prod (fun i _ => Model.reduced_nonneg (Head.hyp B.principal) ha _ _) ?_) (nn S hS)
  intro i _
  change B.edge (v (e i)) (u i) / 1 / a (v (e i)) ≤ f.tail (b i) (d.arc S (e i))
  rw [div_one]
  refine le_trans (div_le_self (B.nn _ _) (ha _)) ?_
  exact ((le_div_iff₀ (by norm_num : (0:ℚ) < 2048)).mpr
    (h.edge (v (e i)) (u i))).trans (f.physical _ _ (hv (e i)))

end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.large_pay
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
