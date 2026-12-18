import Uniform2754ChainWarmProofTraceLagHornerBound
import Uniform2754ChainWarmProofTraceLagLiftEq
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Forward.RoundedRates.Send.Sleep
open Finset Polynomial
open WarmCore.Intake.Light
open WarmCore.Intake.Light.Lag.Horner
open _root_.Uniform2754.Small.Packed (limb)
set_option maxHeartbeats 700000
set_option maxRecDepth 8000

theorem gradedUpper {q L k y t h p b a d : ℕ} {D : Lag.Horner.Deck} {Z : Lag.Horner.Rows}
    (ok : Lag.Horner.Certifies q L (decide (d≤1)) y (q-k) D Z)
    {R : List (Lag.Point × ℕ)} (input : Lag.cohort q k (Lag.Horner.restore D) = R)
    (hk : k≤q) (hn : t+b<26) (hp : p≤q-(k+(t+b)+(h+a))) (he : b+a+(t+h)≤L) :
    graded y q d (k+(t+b)) (h+a) h R (selector t) p ≤
      limb Lag.Horner.radix (Lag.Horner.row Z t h) (Lag.Horner.address q L p b (b+a)) := by
  have cert := Choice.bound (q:=q) (k:=k) (y:=y) (t:=t) (h:=h) (p:=p)
    (b:=b) (a:=a) (d:=d) (D:=D)
    (byDegree y q d (k+(t+b)) (h+a) h R (selector t)) ok
    (fun x => by rw [←gradedEq,input];rfl) hk hn (by omega) he
  rw [byDegree,finsetSum_coeff,sum_eq_single_of_mem p (mem_range.mpr (by omega))] at cert
  · simpa using cert
  intro i _ ne
  simp [Ne.symm ne]

#print axioms gradedUpper
