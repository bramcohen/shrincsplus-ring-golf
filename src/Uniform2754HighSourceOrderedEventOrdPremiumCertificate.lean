import Uniform2754HighSourceOrderedEventOrdPremiumJoint
import Uniform2754HighSourceOrderedEventOrdPremiumLedger

/-! The remaining cell certificate has two semantic price bounds and
a rational check. All-Direct and joint contributions use the same grid. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {q : ℕ} (k : Fin 3) (x : Ticket) (b : ℕ) (R : Finset (Fin 4))
    (H : Fin q → Ticket → Prop) (out : Ticket → RE) (F : ℕ → ℚ)

def sliceCost (S : Finset ↥R) : ℚ :=
  if S = ∅ then gridFee R H out ∅ F else jointFee k x (4*b) R H out F S

def gridReference (p : ↥R → ℚ) : ℚ :=
  ∑ S, gridFee R H out S F * ∏ d ∈ S, p d

structure PriceCertificate (u j : ℕ) (p : ↥R → ℚ) where
  unit : ℚ
  upper : ℕ
  lower : ℕ
  positive : 0 < unit
  joint : ∑ S, sliceCost k x b R H out F S ≤ upper * unit
  independent : lower * unit ≤ gridReference R H out F p
  checked : (upper : ℚ) ≤ allowance u j b R * lower

theorem certified_pool (u j : ℕ) (p : ↥R → ℚ) (ha : 4*b+4 ≤ 46)
    (ho : ∀ y d, (out y).r d = true ↔ resolves k x y (4*b + d.val))
    (c : PriceCertificate k x b R H out F u j p) :
    avg (fun v => Masks.ind (history H v ∧ BlockValid k x (4*b) R v) *
      endValue out (fun e => F (countC e)) v) ≤
      blockScale u j b R * reference R H out p (fun e => F (countC e)) := by
  refine valid_pool k x b R H out _ u j ho p (sliceCost k x b R H out F) ?_ ?_ ?_
  · rw [direct_grid k x (4*b) R H out ho]
    simp [sliceCost]
  · intro S hs
    rw [joint_grid k x (4*b) R H out F ha ho]
    simp [sliceCost,hs.ne_empty]
  · simp only [direct_grid k x (4*b) R H out ho]
    exact allowance_apply u j b R c.positive c.joint c.independent c.checked

#print axioms certified_pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
