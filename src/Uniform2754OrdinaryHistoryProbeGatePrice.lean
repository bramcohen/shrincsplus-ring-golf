import Uniform2754OrdinaryHistoryProbeGate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


namespace Separable
variable {F : Ticket → ℚ} (L : Separable F) (k : Fin 3) (j : ℕ) (r : Ticket)
    (q : Probe) (T : Finset Probe)

def charged (n : ℕ) (v : ℕ → ℚ) :=
  avg (fun x : Bucket n => ((∏ i,F (x i)) * v (countHits k j r q x)) *
    avg (L.witness k j r q T n x).price)

theorem swapped (n : ℕ) (v : ℕ → ℚ) :
    (avg fun a : Ticket => if probe k j r a q then
      F a * adjusted k j r F (T.filter fun p => ¬probe k j r a p) q n v else 0) =
    L.charged k j r q T n v := by
  unfold charged
  simp_rw [←Separable.mean,←avgTimes]
  rw [Paired.swapAvg]
  apply congrArg avg
  funext a
  simp only [adjusted]
  unfold forced
  by_cases h : probe k j r a q
  · rw [if_pos h,←avgTimes]
    apply congrArg avg
    funext x
    rw [needRemainder,Masks.ind,if_pos h,probeInvoice]
    ring
  simp [Masks.ind,h,avgConst]

theorem chargePivot (n : ℕ) (hq : q ∈ T) :
    weightedSweep k j r F (n+1) T =
      (n+1:ℚ)*L.charged k j r q T n reciprocalHits := by
  rw [pivotExact k j r F T q n hq,L.swapped]

#print axioms chargePivot
end Separable
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
