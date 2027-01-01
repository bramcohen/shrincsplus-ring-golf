import HeavyHeadCover2752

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

def surcharge (a : X → ℚ) (E W U : Finset X) :=
  (∏ x ∈ U, a x) * (Head.model B.principal).residual a (U \ E) W

theorem surcharge_nn {a : X → ℚ} (ha : ∀ x, 1 ≤ a x) (E W U : Finset X) :
    0 ≤ B.surcharge a E W U :=
  mul_nonneg (prod_nonneg fun x _ => zero_le_one.trans (ha x))
    (sum_nonneg fun g _ => prod_nonneg fun y _ =>
      Model.reduced_nonneg (Head.hyp B.principal) ha y (g y))

def DirectBound (a d : X → ℚ) (E : Finset X) :=
  ∀ b ∈ B.choices, ∀ y, ∑ x ∈ B.footprint b ∩ E,
    (Head.model B.principal).reduced a y (some x) ≤ d y

def ResidualBound (R : ℚ) (a u : X → ℚ) (E : Finset X) :=
  ∀ W, (∑ b ∈ B.choices, B.mass b * Model.falling R 2048 (B.footprint b).card *
    B.surcharge a E W (B.footprint b)) ≤ B.principal.H * ∏ y ∈ W, u y

theorem ranked_heads {D : X → ℕ} {p : X → ℚ} {R : ℚ}
    (num : B.Numbered D) (cap : B.Quoted p R)
    {a d u : X → ℚ} {E : Finset X} (ha : ∀ x, 1 ≤ a x) (hd : ∀ y, 0 ≤ d y)
    (direct : B.DirectBound a d E) (pay : B.ResidualBound R a u E) :
    jointHeads B.principal (clipped p D) (fun y => u y + d y) := by
  apply Head.joint B.principal _ a d u E (fun _ => le_max_left _ _) ha hd
  · intro U hU y
    obtain ⟨b,hb,rfl⟩ := B.pair_of_support hU
    exact direct b hb y
  intro W
  simp only [mul_assoc]
  exact (B.ranked_sum num cap (B.surcharge a E W) (B.surcharge_nn ha E W)).trans (pay W)

theorem priced_heads
    (I : Uniform2752InteriorBandRates.Inputs) (K : Uniform2752InteriorBandRates.Consts)
    (A : Ledger.Vectors I.j) {q : ℕ} (k : Fin 3) (c : Bucket q) (r : Ticket)
    {D : X → ℕ} {R : ℚ} (num : B.Numbered D)
    (cap : B.Quoted (fun x => Ledger.quote I K A k c r (B.layout.atSite x).role) R)
    {a d u : X → ℚ} {E : Finset X} (ha : ∀ x, 1 ≤ a x) (hd : ∀ y, 0 ≤ d y)
    (direct : B.DirectBound a d E) (pay : B.ResidualBound R a u E) :
    jointHeads B.principal (Ledger.upper I K A B.layout D k c r) (fun y => u y + d y) :=
  B.ranked_heads num cap ha hd direct pay

end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.surcharge_nn
#print axioms MarkerTerms.Menus.Book.ranked_heads
#print axioms MarkerTerms.Menus.Book.priced_heads
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
