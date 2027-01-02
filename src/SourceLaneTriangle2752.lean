import Uniform2754LightLaneSupport
import Uniform2754LightLaneTranspose
import RetainLanePriceProof2752

/-! SourceLean2752.md, Support for the installed Walk transpose. -/
namespace RetainPacked2752.LaneFold
open Finset
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse (lightSumTo_eq)
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
open Terminal (cold_eq hot_eq quiet_eq)
open Sweep (restore)
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
noncomputable section

def callback (q : ℕ) (fee : Tariff) (d : Fin 4) (m r b s A p t : ℕ)
    (quiet : Bool) (D k : ℕ) :=
  fee d m r b s p (if quiet then t else t-1) (min q (s+p)+(q-s-b+A-t)-k) D

theorem asSum (f : ℕ → ℕ) (n : ℕ) :
    RetainPacked2752.add f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [RetainPacked2752.add]
  | succ n ih => rw [RetainPacked2752.add, ih, sum_range_succ]

theorem pay_mul (x y : ℕ) : pay x y = x*y := by
  by_cases h : x=0 <;> simp [pay, h]

theorem asLanes (q : ℕ) (fee : Tariff) (d : Fin 4) (w : State) (s m r : ℕ) :
    lanePrice q fee d w s m r =
      evalLanes (q-w.k) w.x (cold q d w) (hot q d w false) (hot q d w true)
        (callback q fee d m r (q-w.k) s w.x) := by
  simp only [lanePrice, asSum, pay_mul, evalLanes, lightSumTo_eq, lanePay_eq, callback,
    Bool.false_eq_true, if_false, if_true]

theorem triangle (q : ℕ) (fee : Tariff) (d : Fin 4) (w : State) (s m r : ℕ)
    (hq : q ≤ 28) (ha : w.x ≤ q-w.k) :
    lanePrice q fee d w s m r =
    ∑ i ∈ range (min 25 (q-w.k-w.x)+1), ∑ j ∈ range (q-w.k-w.x-i+1),
      cold q d w i j * triangleKernel w.x (hot q d w false) (hot q d w true)
        (callback q fee d m r (q-w.k) s w.x) i j := by
  rw [asLanes]
  refine evalLanes_triangle _ _ _ _ _ _ ha ?_ ?_
  · intro i j hi hij
    exact (cold_eq q d (restore w) i j).trans
      (coldRows_zero hq d (restore w) i j (by omega) hij)
  · intro t k ht htk
    have hw : (restore w).x ≤ 28 := by change w.x ≤ 28; omega
    have h := hotRows_zero hq d (restore w) t k hw (by omega) htk
    exact ⟨(hot_eq q d (restore w) t k).trans h.1,
      (quiet_eq q d (restore w) t k).trans h.2⟩

#print axioms asSum
#print axioms pay_mul
#print axioms asLanes
#print axioms triangle
end
end RetainPacked2752.LaneFold
