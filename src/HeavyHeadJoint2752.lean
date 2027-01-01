import HeavyHeadRow2752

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
namespace Certificate
variable {t}

theorem residual (c : t.Certificate) (ha : ∀ i, 1 ≤ a i)
    (h : B.Images f false x a E) : B.ResidualBound R a (B.headInterior f false) E := by
  intro K
  have split (b : PairKey) :
      B.mass b * Model.falling R 2048 (B.footprint b).card *
        B.surcharge a E K (B.footprint b) ≤
        ∑ W ∈ K.powerset, splitCost B R a E D W (K \ W) b := by
    unfold splitCost Book.surcharge
    rw [← mul_sum,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Model.residual_split (Head.hyp B.principal) ha D)
      (B.full_nn R ha b)
  refine le_trans (sum_le_sum fun b _ => split b) ?_
  rw [sum_comm]
  refine le_trans (sum_le_sum fun W hW => c.row ha h K W (mem_powerset.mp hW)) ?_
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (c.sum_cost K)
    (prod_nonneg fun y _ => f.allowance_nn (B.layout.atSite y))).trans_eq ?_
  rw [mul_assoc]
  have eq : (26:ℚ)^K.card = ∏ _y ∈ K, (26:ℚ) := by rw [prod_const]
  rw [eq,← prod_mul_distrib]
  exact congrArg (B.principal.H * ·) (prod_congr rfl fun y _ => B.unit_eq f y)

theorem heads (c : t.Certificate) (ha : ∀ i, 1 ≤ a i) (h : B.Images f false x a E)
    {N : X → ℕ} {p : X → ℚ} (num : B.Numbered N) (cap : B.Quoted p R) :
    jointHeads B.principal (clipped p N)
      (fun y => B.headInterior f false y + B.headDirect f false y) :=
  B.mixed_heads f false num cap ha h (c.residual ha h)
end Certificate
end Family

end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Family.Certificate.residual
#print axioms MarkerTerms.Menus.Book.Family.Certificate.heads
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
