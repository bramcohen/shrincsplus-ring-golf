import Uniform2754IncompletePrefixGroup
import Uniform2754IncompletePrefixPrimary
import Uniform2754IncompletePrefixExchange
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem
variable {ι : Type} [Fintype ι] {A : Row (j.val+1)} {v : Term (j.val+1)}
variable {C : ℚ} {b c : ℕ} {u : ι → Stem q} {w : ι → ℚ≥0}

def markerBill (R : Roots) (q t L c b r : ℕ) : ℚ :=
  Forest.replay L b ((gapLimit q (t+11+Secondary.height t L) : ℤ) /
    size (Secondary.height t L-b)) (fun z => labelPrice R r z.1) c (-1) 0 true r

theorem PrimaryCover.term (cov : PrimaryCover u w j k L) (p : ι → Fin q → Spot → ℚ)
    (time : j.val+1 ≤ 35) (pos : 0 < c) (nonneg : 0 ≤ C)
    (len : ∀ i, (u i).g = L) (known : ∀ i, (u i).Known k (j.val+1))
    (rates : ∀ i, (u i).Rates k (j.val+1)
      (slotsHere (u i).g (Secondary.height (j.val+1) L)) (p i))
    (zero : ∀ r ≤ q, Required v r → 0 < r → labelPrice A.roots r 0 = 0)
    (lim : ∀ s ∈ Forest.group q (j.val+1) L c b, totalColumn u w p s ≤ C)
    (check : ∀ r ≤ q, Required v r →
      markerBill A.roots q (j.val+1) L c b r ≤ (v.marks r : ℚ)) :
    PrefixCover A k v C (fun z : Bucket q × Ticket => Forest.occurs j k L c b z) := by
  refine explicitCover (h:=Secondary.height (j.val+1) L) u w p
    (Forest.group q (j.val+1) L c b) (by unfold Secondary.height; omega)
    (by unfold Secondary.height; omega) ?_ known rates (fun _ e => cov.forest e) zero ?_
  · intro i s hs
    rw [len i]
    exact Forest.groupSub hs
  intro r le req
  exact (exchange u w p A.roots r lim).trans (mul_le_mul_of_nonneg_left
    ((Forest.groupBill A.roots q (j.val+1) L c b r pos).trans (check r le req)) nonneg)

#print axioms PrimaryCover.term
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
