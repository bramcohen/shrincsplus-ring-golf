import Uniform2754ChainLateProofDpRankDebit
import Uniform2754ChainLateProofDpSiteTurn
import Uniform2754ChainLateProofDpSamples
import Uniform2754ChainLateProofDpFiber
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp
set_option maxRecDepth 6000

theorem witness_point {d : Sample n j} {u : Ranks (Fin n)} {a : Schedule n j}
    (w : witnesses k p d.1 d.2.1 d.2.2.1 d.2.2.2 u a)
    (hj : j < 44) {t : ℕ} (ht : t ≤ j) {i : Fin n}
    (m : i ∈ restart k (rerank k d.1 u.2) (rerankBucket k d.2.1 u) a t)
    (s : Site) {D : ℕ} (dist : rangeCase D)
    (far : distant ((Event.path k d.1).site t) s D)
    (v : Bool) (safe : v → previous d.2.2.1 i t = 0)
    (H : Ticket → Prop) (lane : H = inactive k (rerank k d.1 u.2)
      (rerankBucket k d.2.1 u i) (previous d.2.2.1 i t)) :
    probability (atSite k H t s) / debitAt k d.1 d.2.1 d.2.2.1 t i ≤
      probability H * pointRate (Event.width k) t D v := by
  obtain ⟨r,real⟩ := w.1
  have st : startsAt d.2.2.1 i t := by
    rw [←w.2.2.1]
    exact ⟨by omega,m⟩
  rw [debit_rank k _ _ _ hj u real st ht,lane]
  exact inactive_point w.2.1 w.2.2.1 ht (by omega) m s dist
    (by rw [swapSite _ _ _ _ (by omega)]; exact far) v safe

#print axioms witness_point
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
