import Uniform2754IncompleteD1RouteProfile
import Uniform2754IncompleteD1HistoryBound
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

open LateCount.Full.Alive LateCount.Full.Alive.Prefix LateCount.Full.Alive.RankMask Layout

abbrev RouteCase (q : ℕ) (j : Fin 44) :=
  RawRoute × (Fin q → RawRoute) × Trace q j.val

def caseMass {q : ℕ} (k : Fin 3) (j : Fin 44) (a : RouteCase q j) :=
  routeWeight k j a.2.2 a.1 a.2.1 / Fintype.card (Fin q → RawRoute) / Fintype.card RawRoute

def caseProfile {q : ℕ} (k : Fin 3) (j : Fin 44) (a : RouteCase q j) :=
  routeProfile k j a.2.2 a.1 a.2.1

theorem caseNonneg {q : ℕ} (k : Fin 3) (j : Fin 44) (a : RouteCase q j) :
    0 ≤ caseMass k j a :=
  div_nonneg (div_nonneg (routeNonneg _ _ _ _ _) (by positivity)) (by positivity)

private theorem flatten {X Y T : Type} [Fintype X] [Fintype Y] [Fintype T]
    (m f : X → Y → T → ℚ) :
    avg (fun x => avg (fun y => ∑ t, m x y t * f x y t)) =
    ∑ a : X × Y × T, (m a.1 a.2.1 a.2.2 / Fintype.card Y / Fintype.card X) *
      f a.1 a.2.1 a.2.2 := by
  simp only [avg,Fintype.sum_prod_type,sum_div,div_mul_eq_mul_div]

theorem traceCharges (k : Fin 3) (j : Fin 44) (q d : ℕ) :
    traceAmount k j q d =
      ∑ a : RouteCase q j, caseMass k j a * (caseProfile k j a).vector d := by
  unfold traceAmount traceTotal
  simp only [routePrice]
  exact flatten (fun x y tr => routeWeight k j tr x y)
    (fun x y tr => (routeProfile k j tr x y).vector d)

#print axioms traceCharges
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
