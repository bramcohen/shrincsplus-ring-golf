import Uniform2752LocalFourLaw
import Uniform2754OrdinaryHistoryProbeOwnerExpansion
import Uniform2754OrdinaryHistoryProbeSignedLast
import Uniform2754OrdinaryHistoryProbePoolPrior
import Alias29PinWideEnroll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

/-!
Statement and proofs; built by the lead before landing.

LocalFour section 2: a bid row can be repriced at a nonlive history without changing
its draw. `idleRepriced ...` keeps the choices, pool and pay of `R`, has status
pending, constant cost `Warm.basicWeight v N` and mass `N`. Its access field is
`LocalFour.basicLaw` at the transported history; `direct_congr` shows that the direct
sum depends only on choices, pool and pay.
-/
namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Pool Pool.BidRow
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}
variable [Fintype N] [DecidableEq N]

def idleRepriced {u : ℕ} {key : X → Fin u} {Z : Finset X} {Nj : ℚ} {v : Status}
    (hu : Width u) (hw : (w.site 0).val < u)
    (next : Paired.History p key w Z 9 Nj v) (nv : v.live=false)
    (R : BidRow I p w q) (sub : ∀ i,R.pool i ⊆ Z) : BidRow I p w q where
  choices := R.choices
  pay := R.pay
  low := R.low
  pool := R.pool
  cost := fun _ => Reentry.Partial.Warm.basicWeight v Nj
  status := fun _ => Status.pending
  away := fun _ => rfl
  access t i := by
    have h := Seam.Pool.priorHistory (key:=key) q t (le_refl 9) (Reentry.Partial.Flex.Wide.smaller next (sub i))
    have hw' : ((Pool.target (futureTargets w q) t).site 0).val < u := by
      rw [Seam.Pool.targetSite q t w 0 (by decide)]
      exact hw
    have l := Reentry.Partial.Warm.LocalFour.basicLaw hu hw' h nv
    show Seam.Qualified p _ (R.pool i) Status.pending (Reentry.Partial.Warm.basicWeight v Nj)
    unfold Seam.Qualified
    rw [if_neg (by decide)]
    exact l
  mass := fun _ => Nj
  major := fun _ => by
    simp only [Reentry.Partial.Warm.basicWeight,Bool.false_eq_true,↓reduceIte,le_refl]

theorem idleRepriced_M {u : ℕ} {key : X → Fin u} {Z : Finset X} {Nj : ℚ} {v : Status}
    (hu : Width u) (hw : (w.site 0).val < u)
    (next : Paired.History p key w Z 9 Nj v) (nv : v.live=false)
    (R : BidRow I p w q) (sub : ∀ i,R.pool i ⊆ Z) :
    (idleRepriced hu hw next nv R sub).M = (∑ i ∈ R.choices,R.pay i) * Nj := by
  simp only [BidRow.M,idleRepriced,sum_mul]

theorem idleRepriced_b {u : ℕ} {key : X → Fin u} {Z : Finset X} {Nj : ℚ} {v : Status}
    (hu : Width u) (hw : (w.site 0).val < u)
    (next : Paired.History p key w Z 9 Nj v) (nv : v.live=false)
    (R : BidRow I p w q) (sub : ∀ i,R.pool i ⊆ Z) :
    (idleRepriced hu hw next nv R sub).b =
      (∑ i ∈ R.choices,R.pay i) * Reentry.Partial.Warm.basicWeight v Nj true := by
  simp only [BidRow.b,idleRepriced,sum_mul]

theorem direct_congr (v : Vector11 → ℚ) (C : N → Center.Row p w) (a a' : Fin n → BidRow I p w q)
    (hc : ∀ k,(a' k).choices=(a k).choices) (hp : ∀ k,(a' k).pool=(a k).pool)
    (hy : ∀ k,(a' k).pay=(a k).pay) : direct v C a' = direct v C a := by
  have hd (k) : PhysicalSum.domain (a' k) = PhysicalSum.domain (a k) := by
    simp only [PhysicalSum.domain,hc k,hp k]
  have hf (k) (z : PhysicalSum.Atom I X) : PhysicalSum.fee v (a' k) z = PhysicalSum.fee v (a k) z := by
    simp only [PhysicalSum.fee,hy k]
  unfold direct
  simp only [hd,hf]

#print axioms idleRepriced_M
#print axioms idleRepriced_b
#print axioms direct_congr
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
