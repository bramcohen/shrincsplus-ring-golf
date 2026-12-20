import Uniform2754IncompletePrefixOutlineArea
import Uniform2754IncompletePrefixOutlineCover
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
variable {h : ℕ} {A : Row (j.val+1)} {S : Finset Layout.Outline}

def AreaTable (A : Row t) (q L h : ℕ) (S : Finset Layout.Outline) :=
  (t+11+h < 46 → ResidualCheck q (t+11) h ((L:ℤ)*size h).toNat) ∧
    ∃ v : Tilt q t h L, ∀ r ≤ q, Required (A.tilt L) r →
      (0 < r → labelPrice A.roots r 0 = 0) ∧
      ∃ x : ℚ, 0 < x ∧
        ∑ o ∈ S, Layout.areaRate (L:=L) v A.roots r (A.tiltPrice L) x o ≤
          (A.area L : ℚ) * ((A.tilt L).marks r : ℚ) * x^r

theorem AreaTable.invoice (tab : AreaTable A q L h S) (ok : Layout.Covers j k L q S) :
    AreaInvoice (j:=j) A k q L h := by
  obtain ⟨check,v,terms⟩ := tab
  refine ⟨check,v,fun r hr req => ?_⟩
  obtain ⟨zero,x,hx,lim⟩ := terms r hr req
  have hp : 0 ≤ (A.tiltPrice L : ℚ) := by positivity
  exact ⟨zero,x,Layout.areaRate (L:=L) v A.roots r (A.tiltPrice L) x,hx,
    fun d => Layout.fromArea d v A.roots r hp hx.le,
    (ok.bound (fun o _ => Layout.areaRateNN (L:=L) v A.roots r hp hx.le o)).trans lim⟩

#print axioms AreaTable.invoice
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
