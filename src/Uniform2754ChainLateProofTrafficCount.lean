import Uniform2754ChainLateProofTraffic
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


open Reentry.Paired Reentry.Paired.Forest Paths

theorem trafficTransfer (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (r : Fin n → ℕ)
    (q : Fin 11 → Fin n → Choice) :
    jointPrice k x y j r q ≤
      table (trafficEdges (traffic k x y r) j) (oneSlotCost j q) 0 false := by
  let V := table (trafficEdges (traffic k x y r) j) (oneSlotCost j q)
  apply twoState k x y j r q V (fun _ => le_rfl)
  intro b u
  refine le_trans ?_ (tableStep _ _ b u).ge
  exact sum_le_sum_of_subset_of_nonneg (trafficSandwich k x y j r b u).1
    (fun d _ _ => mul_nonneg (slotNN _ _ _ _) (nonnegTable _ _ (slotNN _ _) _ _))



def trafficCost (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (p : Profile) (r : Fin n → ℕ) :=
  if h : r ∈ freeEnds k x y j p then
    netCharge k x y j r (mem_filter.mp h).2.choose *
      table (trafficEdges (traffic k x y r) j) (oneSlotCost j (freeRuns h).choose) 0 false
  else 0

theorem trafficStep {y : Bucket n} {r : Fin n → ℕ} {p : Profile}
    (h : r ∈ endSet k x y j p) :
    costAt k x y j p r * jointCharge k x y j p r ≤ trafficCost k x y j p r ∧
      trafficCost k x y j p r ≤ tightCost k x y j p r := by
  have m := freeCover k x y j p h
  let q := (freeRuns m).choose
  have e : jointPrice k x y j r (chooseRuns h).choose = jointPrice k x y j r q :=
    sum_congr rfl fun d _ => sameCost (chooseRuns h).choose_spec (freeRuns m).choose_spec _
  have pos := (chargedEnd h).1
  rw [jointCharge,dif_pos h,e,trafficCost,tightCost,dif_pos m,dif_pos m]
  rw [costAt,dif_pos h] at pos ⊢
  exact ⟨mul_le_mul_of_nonneg_left (trafficTransfer _ _ _ _ _ _) pos,
    mul_le_mul_of_nonneg_left (tableMono (fun b u => (trafficSandwich k x y j r b u).2) _ (slotNN j q) _ _) pos⟩

variable {B : Type} [Fintype B] [DecidableEq B]

theorem trafficHistogram (k : Fin 3) (hn : 0<n) (hj : j<44) (p : Profile)
    (code : Ticket → Ticket → ℕ → B) (P : Ticket → (B → ℕ) → ℚ)
    (nn : ∀ x h, 0 ≤ P x h)
    (upper : ∀ x (y : Bucket n), ∀ r ∈ endSet k x y j p,
      trafficCost k x y j p r ≤ P x (freq (fun i => code x (y i) (r i)))) :
    census k hn hj p ≤ Load.unitCap k * avg (fun x => wordSum k n j x (code x) (P x)) := by
  refine le_trans (jointCensus k hn hj p).1 ?_
  unfold jointBill
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  apply avgMono
  intro x
  rw [← groupedWords]
  apply avgMono
  intro y
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (supportByLabel k x y j p)
    (fun _ _ _ => nn x _))
  exact sum_le_sum fun r h => (trafficStep h).1.trans (upper x y r h)

theorem trafficMultiset (k : Fin 3) (hn : 0<n) (hj : j<44) (p : Profile)
    (code : Ticket → Ticket → ℕ → B) (P : Ticket → (B → ℕ) → ℚ)
    (nn : ∀ x h, 0 ≤ P x h)
    (upper : ∀ x (y : Bucket n), ∀ r ∈ endSet k x y j p,
      trafficCost k x y j p r ≤ P x (freq (fun i => code x (y i) (r i))))
    (rate : Ticket → B → ℚ)
    (up : ∀ x v, avg (wordMultiplicity k x j (code x) v) ≤ rate x v) :
    census k hn hj p ≤ Load.unitCap k * avg (fun x =>
      ∑ h ∈ bins n B, P x h * multinomialWeight n h (rate x)) := by
  refine le_trans (trafficHistogram k hn hj p code P nn upper) ?_
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  apply avgMono
  intro x
  apply sum_le_sum
  intro h m
  apply countPrice n h m _ (nn x h) _ _ _ (up x)
  intro v
  exact div_nonneg (sum_nonneg (fun y _ => Nat.cast_nonneg _)) (Nat.cast_nonneg _)
#print axioms trafficMultiset
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
