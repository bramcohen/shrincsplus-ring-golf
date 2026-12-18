import Uniform2754SmallAll
import Uniform2754SmallGrid
import Uniform2754SmallReplay0
import Uniform2754SmallReplay1
import Uniform2754SmallReplay2
import Uniform2754SmallReplay3
import Uniform2754SmallReplay4
import Uniform2754SmallReplay5
import Uniform2754ChainBinsPlane0
import Uniform2754ChainBinsPlane1
import Uniform2754ChainBinsPlane2
import Uniform2754ChainBinsPlane3
import Uniform2754ChainBinsPlane4
import Uniform2754ChainBinsPlane5
namespace Uniform2754.Small.Packed.Series
open Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Spill
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

theorem low_exact (s : ℕ) (hs : s<6) (k m : ℕ) (hk : k+m ≤ 8) (i : ℕ) (hi : i ≤ k+m) :
    template s k m i = low s k m i := by
  interval_cases s
  · exact Dense.histogram plane0 (Dense.S0.passed k (by omega)) hk i hi
  · exact Dense.histogram plane1 (Dense.S1.passed k (by omega)) hk i hi
  · exact Dense.histogram plane2 (Dense.S2.passed k (by omega)) hk i hi
  · exact Dense.histogram plane3 (Dense.S3.passed k (by omega)) hk i hi
  · exact Dense.histogram plane4 (Dense.S4.passed k (by omega)) hk i hi
  · exact Dense.histogram plane5 (Dense.S5.passed k (by omega)) hk i hi

theorem fallback {H : Type} [Fintype H] [DecidableEq H] {u : ℕ} (hu : Width u)
    (hn : 1 ≤ Fintype.card H) (cap : Fintype.card H ≤ 28) :
    Receipt (H:=H) u (fun b => scalarTable (111/100) (bound (bank (Fintype.card H)) u b)) :=
  scalarAll hu hn cap (templates low (fun s hs k m hk i hi => (low_exact s hs k m hk i hi).le) _ _)

theorem fallbackRadius {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ} (hu : Width u)
    (hn : 1 ≤ Fintype.card H) (cap : Fintype.card H ≤ 28) (hb : b < 11)
    (s : H → Paired.ChainHistory.Kind) (hs : valid b s) :
    Radius u b s (111/100) (bound (bank (Fintype.card H)) u (b+1))
      (Packed.radius low (Fintype.card H) (bank (Fintype.card H)) u b (size s .center)) 8 :=
  radius_proof (allIssued _ hn cap) hu cap
    (templates low (fun j hj k m hk i hi => (low_exact j hj k m hk i hi).le) _ _) hb s hs

#print axioms low_exact
#print axioms fallback
#print axioms fallbackRadius
end Uniform2754.Small.Packed.Series
