import HeavyHeadGroup2752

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

namespace Family
variable {B f} {D : Finset X} {R : ℚ} (t : B.Family f R a E D)
structure Certificate (t : B.Family f R a E D) where
  F : ∀ k : ℕ, ℕ → Finset Arc → (Fin k → Fin 3) → ℚ
  maxima : ∀ k l, View.Maxima t.menu (fun S => (t.group S).price l) (F k l)
  budget : ∀ n ≤ Fintype.card X,
    Model.binSum (fun k l => View.eraseBill t.menu (F k l)) n ≤ B.principal.H * 26^n

namespace Certificate
variable {t} (c : t.Certificate)

def cost (k l : ℕ) := View.eraseBill t.menu (c.F k l)

theorem row (c : t.Certificate) (ha : ∀ i, 1 ≤ a i) (h : B.Images f false x a E)
    (K W : Finset X) (hw : W ⊆ K) :
    (∑ b ∈ B.choices, splitCost B R a E D W (K \ W) b) ≤
      c.cost W.card (K \ W).card * ∏ y ∈ K, B.unitInterior f y := by
  have le := B.large_pay f ha h t.menu (fun S => (t.group S).donors) t.large W
    (fun S => (t.group S).price (K \ W).card) (fun S _ => t.price_nn S _)
    (c.F W.card (K \ W).card) (c.maxima _ _)
  refine (t.combined ha h W (K \ W)).trans ?_
  refine (mul_le_mul_of_nonneg_right le
    (prod_nonneg fun y _ => f.allowance_nn (B.layout.atSite y))).trans_eq ?_
  rw [mul_assoc,mul_comm (∏ y ∈ W, B.unitInterior f y),prod_sdiff hw] <;> rfl

theorem sum_cost (c : t.Certificate) (K : Finset X) :
    (∑ W ∈ K.powerset, c.cost W.card (K \ W).card) ≤ B.principal.H * 26^K.card := by
  let g := fun i => c.cost i (K.card-i)
  have eq : (∑ W ∈ K.powerset, c.cost W.card (K \ W).card) =
      ∑ W ∈ K.powerset, g W.card := by
    exact sum_congr rfl fun W hW => by rw [card_sdiff_of_subset (mem_powerset.mp hW)]
  rw [eq,sum_powerset_apply_card]
  simp only [nsmul_eq_mul,g]
  exact c.budget K.card (card_le_univ _)
end Certificate
end Family

end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Family.Certificate.row
#print axioms MarkerTerms.Menus.Book.Family.Certificate.sum_cost
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
