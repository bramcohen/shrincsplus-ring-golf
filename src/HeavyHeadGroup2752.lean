import HeavyHeadFamilies2752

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
def splitCost (B : Book X) (R : ℚ) (a : X → ℚ) (E D W U : Finset X) (b : PairKey) :=
  B.fullPrice R a b *
    ((Head.model B.principal).residual a ((B.footprint b \ E) \ D) W *
      (Head.model B.principal).residual a ((B.footprint b \ E) ∩ D) U)

theorem res_nn (B : Book X) (ha : ∀ i, 1 ≤ a i) (m K : Finset X) :
    0 ≤ (Head.model B.principal).residual a m K :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => Model.reduced_nonneg (Head.hyp B.principal) ha _ _

theorem price_nn (S : Finset Arc) (l : ℕ) : 0 ≤ (t.group S).price l :=
  mul_nonneg (t.group S).scale0 (by positivity)

theorem group_bound (ha : ∀ i, 1 ≤ a i) (h : B.Images f false x a E)
    (W U : Finset X) (S : Finset Arc) (hs : S ∈ t.menu.sets) :
    (∑ p ∈ (t.group S).F, splitCost B R a E D W U (t.key S p)) ≤
      (Head.model B.principal).residual a (t.group S).donors W *
        (t.group S).price U.card * ∏ y ∈ U, B.unitInterior f y := by
  have small := B.small_pay f ha h (t.group S).G U (t.group S).F (t.group S).mon (t.placed S hs)
  have big := res_nn B ha (t.group S).donors W
  have total := mul_le_mul_of_nonneg_left small (mul_nonneg big (t.group S).scale0)
  unfold Small.Lists.price
  simp only [mul_assoc] at total ⊢
  refine le_trans ?_ total
  simp only [mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [splitCost,t.fixed S hs p hp,t.small S hs p hp]
  refine (mul_le_mul_of_nonneg_right (t.charge S hs p hp)
    (mul_nonneg big (res_nn B ha _ _))).trans ?_
  exact le_of_eq (by ring)

theorem combined (ha : ∀ i, 1 ≤ a i) (h : B.Images f false x a E)
    (W U : Finset X) :
    (∑ b ∈ B.choices, splitCost B R a E D W U b) ≤
      (∑ S ∈ t.menu.sets, (Head.model B.principal).residual a (t.group S).donors W *
        (t.group S).price U.card) * ∏ y ∈ U, B.unitInterior f y := by
  have nn : ∀ b, 0 ≤ splitCost B R a E D W U b := fun b =>
    mul_nonneg (B.full_nn R ha b)
      (mul_nonneg (res_nn B ha _ _)
        (res_nn B ha _ _))
  rw [sum_mul]
  exact (t.distribute _ nn).trans (sum_le_sum fun S hs => t.group_bound ha h W U S hs)
end Family

end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Family.res_nn
#print axioms MarkerTerms.Menus.Book.Family.price_nn
#print axioms MarkerTerms.Menus.Book.Family.group_bound
#print axioms MarkerTerms.Menus.Book.Family.combined
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
