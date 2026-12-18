import Uniform2754ChainLateProofRegions
import Uniform2754ChainLateProofGrid
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

variable (k : Fin 3) (hn : 0<n) (hj : j<44)

def regionLabel (x : Ticket) (H : Region n) :=
  (exactSnapshot (representative k hn hj x H)).profile

def regionWeight (x : Ticket) (H : Region n) :=
  let v := representative k hn hj x H
  probability H * (leave v (exactSnapshot v).keep).cost

def census (p : Profile) :=
  Load.unitCap k * avg (fun x : Ticket =>
    ∑ H ∈ (regions k hn hj x).filter (fun H => regionLabel k hn hj x H = p),
      regionWeight k hn hj x H)

theorem censusNN (p : Profile) : 0 ≤ census k hn hj p := by
  apply mul_nonneg (Load.capPos _)
  unfold avg
  refine div_nonneg (sum_nonneg fun x _ => sum_nonneg fun H _ => ?_) (by positivity)
  unfold regionWeight
  dsimp only
  apply mul_nonneg (probNN _)
  exact prod_nonneg fun i _ => zero_le_one.trans (Reserve.one _ i)

theorem measured {h : ℕ} (up : n≤28) (lo : 2≤h) (hh : h≤11)
    (last : j+h≤46) (c : Fin 9) (mass : Profile → ℚ)
    (upper : ∀ p ∈ grid n, census k hn hj p ≤ mass p) :
    occurrenceCost (completeClass j h hh c) k n ≤ projectedBill n j h c (total (grid n) mass k n j) := by
  refine byFundedProfile (regions k hn hj) (representative k hn hj)
    (fun x H => leave _ (exactSnapshot (representative k hn hj x H)).keep)
    (regionLabel k hn hj) (grid n) mass up (by omega) lo hh last c (regionCover k hn hj)
    (fun x H _ => inGrid _) (fun x H _ => (exactSnapshot _).rates) ?_
    (fun p hp => (censusNN k hn hj p).trans (upper p hp))
  intro p hp
  refine le_trans ?_ (upper p hp)
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  apply avgMono
  intro x
  apply sum_le_sum
  intro H hH
  have eq := (represents k hn hj x (mem_filter.mp hH).1).1
  rw [eq]
  exact le_rfl

theorem censusBound {h : ℕ} (up : n≤28) (lo : 2≤h) (hh : h≤11)
    (last : j+h≤46) (c : Fin 9) :
    occurrenceCost (completeClass j h hh c) k n ≤
      projectedBill n j h c (total (grid n) (census k hn hj) k n j) :=
  measured k hn hj up lo hh last c _ (fun _ _ => le_rfl)
#print axioms censusBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
