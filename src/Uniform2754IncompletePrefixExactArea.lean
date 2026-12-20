import Uniform2754IncompletePrefixExactFollow
import Uniform2754IncompletePrefixWeightedSum
import Uniform2754IncompletePrefixAreaInvoice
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

def ExactArea (A : Row t) (m q L h : ℕ) :=
  (t+11+h < 46 → ResidualCheck q (t+11) h ((L:ℤ)*size h).toNat) ∧
    ∃ v : Tilt q t h L, ∀ r ≤ q, Required (A.tilt L) r →
      (0 < r → labelPrice A.roots r 0 = 0) ∧
      ∃ x : ℚ, 0 < x ∧
        Layout.areaScale (L:=L) v A.roots r (A.tiltPrice L) x *
          Layout.unitTotal m q L (A.tiltPrice L)
            (Layout.spotBonus (L:=L) exactFollow v A.roots r (A.tiltPrice L) x) ≤
          (A.area L : ℚ) * ((A.tilt L).marks r : ℚ) * x^r

theorem ExactArea.invoice {m h : ℕ} {A : Row (j.val+1)}
    (tab : ExactArea A m q L h) (small : m ≤ Layout.minAge k (j.val+1)) :
    AreaInvoice (j:=j) A k q L h := by
  obtain ⟨check,v,terms⟩ := tab
  refine ⟨check,v,fun r hr req => ?_⟩
  obtain ⟨zero,x,hx,lim⟩ := terms r hr req
  have hp : 0 ≤ (A.tiltPrice L : ℚ) := (A.tiltPrice L).property
  let F := Layout.spotBonus (L:=L) exactFollow v A.roots r (A.tiltPrice L) x
  have hf := Layout.spotOne (L:=L) exactFollowNN v A.roots r hp hx.le
  refine ⟨zero,x,Layout.weightedArea (L:=L) v A.roots r (A.tiltPrice L) x F,hx,?_,?_⟩
  · intro d
    exact Layout.weightedCap d (U:=exactFollow) (flatExact d) v A.roots r hp hx.le
  exact (Layout.weightedSum (j:=j) (L:=L) small v A.roots r hp hx.le hf).trans lim

#print axioms ExactArea.invoice
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
