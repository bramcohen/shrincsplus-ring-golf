import Uniform2754ChainLateProofDpBinomial
import Uniform2754ChainLateProofVirgin
import Uniform2754ChainLateProofStop
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
variable {n : ℕ} (k : Fin 3) (x : Ticket)

def initialSet (y : Bucket n) := selectedSet (fun v => together k x v 0) y

theorem initial_average (f : ℕ → ℚ) (n : ℕ) :
    avg (fun y : Bucket n => f (initialSet k x y).card) =
      ∑ i ∈ range (n+1), (n.choose i : ℚ) *
        ((1 / (Event.width k : ℚ)) ^ i * (1 - 1 / (Event.width k : ℚ)) ^ (n-i) * f i) := by
  have on : probability (fun v => together k x v 0) = 1 / Event.width k := by
    unfold probability Masks.ind together
    simp_rw [firstSite k x]
    simpa only [segment,pow_zero,mul_one,range_one,sum_singleton] using
      startMean k (t:=0) (by decide) (Event.owner k x) (fun _ => 1)
  have off : probability (fun v => ¬together k x v 0) = 1 - 1 / Event.width k := by
    have ne : (Event.width k : ℚ) ≠ 0 := by exact_mod_cast (Event.limits k).1.ne'
    unfold together
    simp_rw [firstSite k x]
    change probability (offOwner k (Event.owner k x)) = _
    rw [offProb,sub_div,div_self ne]
  unfold initialSet
  rw [select_mean,on,off]

#print axioms initial_average
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
