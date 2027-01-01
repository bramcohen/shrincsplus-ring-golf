import HeavyHeadHits2752
import HeavyHeadPay2752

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
variable (f : View) (tr : Bool)

def headDirect (y : X) := f.directPart tr (B.layout.atSite y) / 2048
def headInterior (y : X) := f.interiorPart tr (B.layout.atSite y) / 2048

theorem head_fee (y : X) (eq : f.t = B.layout.first) :
    (B.headInterior f tr y + B.headDirect f tr y) * 2048 =
      Ledger.first tr (decide ((B.layout.atSite y).role = .guard))
        ((B.layout.atSite y).role.date-B.layout.first.val) := by
  rw [headInterior,headDirect,f.total,div_mul_cancel₀ _ (by norm_num : (2048:ℚ) ≠ 0),
    View.offset,eq] <;> rfl

structure Images (x : X → Arc) (a : X → ℚ) (E : Finset X) : Prop where
  ok : ∀ y, f.Allowed (B.layout.atSite y)
  edge : ∀ i y, B.edge i y * 2048 ≤ excess (B.layout.atSite i) (B.layout.atSite y)
  sites : ∀ b ∈ B.choices, f.DirectSites tr B.layout.atSite x a (B.footprint b ∩ E)

theorem cap_direct {x : X → Arc} {a : X → ℚ} {E : Finset X}
    (ha : ∀ i, 1 ≤ a i) (h : B.Images f tr x a E) :
    B.DirectBound a (B.headDirect f tr) E := by
  intro b hb y
  have cost := (h.sites b hb).bound (B.layout.atSite y) (h.ok y)
  refine le_trans ?_ (div_le_div_of_nonneg_right cost (by norm_num : (0:ℚ) ≤ 2048))
  rw [sum_div]
  apply sum_le_sum
  intro i _
  change B.edge i y / 1 / a i ≤ excess _ _ / a i / 2048
  rw [div_one,div_right_comm (excess _ _)]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ (by norm_num : (0:ℚ) < 2048)).mpr
    (h.edge i y)) (zero_le_one.trans (ha i))

theorem mixed_heads {D : X → ℕ} {p : X → ℚ} {R : ℚ}
    (num : B.Numbered D) (cap : B.Quoted p R)
    {x : X → Arc} {a : X → ℚ} {E : Finset X}
    (ha : ∀ i, 1 ≤ a i) (h : B.Images f tr x a E)
    (pay : B.ResidualBound R a (B.headInterior f tr) E) :
    jointHeads B.principal (clipped p D) (fun y => B.headInterior f tr y + B.headDirect f tr y) :=
  B.ranked_heads num cap ha
    (fun _ => div_nonneg (f.direct_nn tr _) (by norm_num)) (B.cap_direct f tr ha h) pay

end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.head_fee
#print axioms MarkerTerms.Menus.Book.cap_direct
#print axioms MarkerTerms.Menus.Book.mixed_heads
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
