import Uniform2754OrdinaryHistoryProbeOrderedInvoice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Pool
open Uniform2754.HighSource
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


open Signed

theorem invoiceAt (T : Rolling.Table) (c k n h : ℕ) (r s : ℚ) :
    mix (List.replicate k (1,r) ++ List.replicate n (1,s))
      (fun j => (j.factorial:ℚ) * T (Rolling.terminal c j)) h =
    ∑ i ∈ range (k+1), (k.choose i:ℚ)*r^i *
      ∑ j ∈ range (n+1), (n.choose j:ℚ)*s^j *
        ((h+i+j).factorial * T (Rolling.terminal c (h+i+j))) := by
  rw [←nest,homogeneous]
  simp only [homogeneous]

theorem orderedPrefix (T : Rolling.Table) (c k n : ℕ) (r s : ℚ) (L : List (ℚ × ℚ)) :
    Rolling.ordered T c (L ++ (List.replicate k (1,r) ++ List.replicate n (1,s))) =
    mix L (fun h =>
      ∑ i ∈ range (k+1), (k.choose i:ℚ)*r^i *
        ∑ j ∈ range (n+1), (n.choose j:ℚ)*s^j *
          ((h+i+j).factorial * T (Rolling.terminal c (h+i+j)))) 0 := by
  rw [Rolling.ordered,←nest]
  exact congrArg (fun f => mix L f 0) (funext fun h => invoiceAt T c k n h r s)

#print axioms orderedPrefix
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
