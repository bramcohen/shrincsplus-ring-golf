import HeavyHeadColumn2752
import HeavyHeadThree2752
import Uniform2752InteriorBandPhysicalList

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

open Contacts.Sieve.Large.Direct.Late
variable (f : View) {x : X → Arc} {a : X → ℚ} {E : Finset X}

def unitInterior (y : X) := f.allowance (B.layout.atSite y)

theorem unit_eq (y : X) :
    26 * B.unitInterior f y = B.headInterior f false y := by
  unfold unitInterior View.allowance headInterior
  ring

theorem edge_cell (ha : ∀ i, 1 ≤ a i) (h : B.Images f false x a E)
    (i y : X) (p : Marker)
    (loc : f.Located (Contacts.Sieve.Small.age p) (B.layout.atSite i) p.2.val) :
    (Head.model B.principal).reduced a y (some i) ≤
      f.cell (B.layout.atSite y) (Contacts.Sieve.Small.age p) p.2.val := by
  change B.edge i y / 1 / a i ≤ _
  rw [div_one]
  apply le_trans (div_le_self (B.nn i y) (ha i))
  exact ((le_div_iff₀ (by norm_num : (0:ℚ) < 2048)).mpr (h.edge i y)).trans
    (f.physical _ _ loc)

theorem small_pay (ha : ∀ i, 1 ≤ a i) (h : B.Images f false x a E)
    {k : ℕ} (G : Finset ℤ) (K : Finset X)
    (F : Finset (Fin k → Marker)) (m : (Fin k → Marker) → Finset X)
    (sites : ∀ p ∈ F, ∃ v : m p ↪ Fin k, ∀ j : m p,
      f.Located (Contacts.Sieve.Small.age (p (v j))) (B.layout.atSite j) (p (v j)).2.val) :
    (∑ p ∈ F, (∏ j, Contacts.Sieve.Small.weight G (p j)) *
      (Head.model B.principal).residual a (m p) K) ≤
      (k.descFactorial K.card : ℚ) * ((3 * G.card : ℚ)^(k-K.card) *
        ((3 * 1024)^K.card * ∏ y ∈ K, B.unitInterior f y)) := by
  let u : Fin K.card ≃ K := (Fintype.equivFinOfCardEq (Fintype.card_coe K)).symm
  let rate := fun (i : Fin K.card) (p : Marker) =>
    f.cell (B.layout.atSite (u i)) (Contacts.Sieve.Small.age p) p.2.val
  refine Contacts.Sieve.Small.residual_bound (Head.hyp B.principal) ha G u
    (B.unitInterior f) (fun _ => f.allowance_nn _) rate (fun _ _ => f.cell_nn _ _ _) ?_ F m ?_
  · intro i b
    let z : Fin 9 := ⟨6+b.val,by omega⟩
    have cap := f.column_cap (B.layout.atSite (u i)) z 257 (h.ok _) (by change 3 ≤ 6+b.val; omega)
    simpa only [rate,Contacts.Sieve.Small.age,Contacts.Sieve.Small.factor,unitInterior,z,
      show 6+b.val+1 = 7+b.val by omega] using cap
  intro p hp
  obtain ⟨v,hv⟩ := sites p hp
  exact ⟨v,fun i j => B.edge_cell f ha h j (u i) (p (v j)) (hv j)⟩

end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.unit_eq
#print axioms MarkerTerms.Menus.Book.edge_cell
#print axioms MarkerTerms.Menus.Book.small_pay
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
