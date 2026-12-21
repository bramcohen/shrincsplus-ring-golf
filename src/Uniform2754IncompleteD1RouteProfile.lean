import Uniform2754IncompleteD1TraceAmount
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

variable {q : ℕ}

theorem rankNonneg (s : Tests (Fin q)) : 0 ≤ s.cost := by
  unfold Tests.cost
  apply prod_nonneg
  intro b _
  rw [price_eq,avg]
  exact div_nonneg (sum_nonneg fun _ _ => probNN _) (by positivity)

def routeWeight (k : Fin 3) (j : Fin 44) (tr : Trace q j.val)
    (x : RawRoute) (y : Fin q → RawRoute) :=
  if LateCount.Full.Alive.Prefix.Legal k (dummy x) (fun a => dummy (y a)) tr then
    (LateCount.Full.Alive.Prefix.calendar k (dummy x) (fun a => dummy (y a)) tr).tests.cost else 0

theorem routeNonneg (k : Fin 3) (j : Fin 44) (tr : Trace q j.val)
    (x : RawRoute) (y : Fin q → RawRoute) : 0 ≤ routeWeight k j tr x y := by
  unfold routeWeight
  split
  · exact rankNonneg _
  exact le_rfl

def routeRates (k : Fin 3) (j : Fin 44) (tr : Trace q j.val)
    (x : RawRoute) (y : Fin q → RawRoute) :=
  decodedRate k j.val (dummy x) (fun a => dummy (y a))
    (LateCount.Full.Alive.Prefix.observed k (dummy x) (fun a => dummy (y a)) tr (j.val+1))

theorem routeTier (k : Fin 3) (j : Fin 44) (tr : Trace q j.val)
    (x : RawRoute) (y : Fin q → RawRoute) (a : Fin q) :
    let r := routeRates k j tr x y a
    r = 1 ∨ r = 2 ∨ r = 4 ∨ r = 8 := by
  simp only [routeRates,decodedRate,baseFee,priorFee]
  split_ifs <;> norm_num

def routeProfile (k : Fin 3) (j : Fin 44) (tr : Trace q j.val)
    (x : RawRoute) (y : Fin q → RawRoute) :=
  Layout.counts univ (routeRates k j tr x y)

theorem routePrice (k : Fin 3) (j : Fin 44) (tr : Trace q j.val)
    (x : RawRoute) (y : Fin q → RawRoute) (d : ℕ) :
    (selectedQuote k (dateTariff k j d) tr x y).price =
      routeWeight k j tr x y * (routeProfile k j tr x y).vector d := by
  unfold routeProfile
  rw [←vectorEq _ (routeTier k j tr x y)]
  simp only [TraceQuote.price,selectedQuote,dateTariff,decodedCost,routeWeight,routeRates]
  split
  · exact mul_comm _ _
  simp

#print axioms routeNonneg
#print axioms routePrice
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
