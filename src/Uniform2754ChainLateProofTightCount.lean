import Uniform2754ChainLateProofEndRoles
import Uniform2754ChainLateProofMultinomial
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Paired Reentry.Paired.Forest Paths

def tightCost (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (p : Profile) (r : Fin n → ℕ) :=
  if h : r ∈ freeEnds k x y j p then
    netCharge k x y j r (mem_filter.mp h).2.choose *
      table (tightEdges k x y j r) (oneSlotCost j (freeRuns h).choose) 0 false
  else 0

theorem tightStep {y : Bucket n} {r : Fin n → ℕ} {p : Profile}
    (h : r ∈ endSet k x y j p) :
    costAt k x y j p r * jointCharge k x y j p r ≤ tightCost k x y j p r ∧
      tightCost k x y j p r ≤ freeCost k x y j p r := by
  have m := freeCover k x y j p h
  let q := (freeRuns m).choose
  have e : jointPrice k x y j r (chooseRuns h).choose = jointPrice k x y j r q :=
    sum_congr rfl fun d _ => sameCost (chooseRuns h).choose_spec (freeRuns m).choose_spec _
  have pos := (chargedEnd h).1
  rw [jointCharge,dif_pos h,e,tightCost,freeCost,dif_pos m,dif_pos m]
  rw [costAt,dif_pos h] at pos ⊢
  exact ⟨mul_le_mul_of_nonneg_left (tightTransfer _ _ _ _ _ _) pos,
    mul_le_mul_of_nonneg_left (locallyTighter _ _ _ _ _ _) pos⟩

variable {B : Type} [Fintype B] [DecidableEq B]

theorem tightHistogram (k : Fin 3) (hn : 0<n) (hj : j<44) (p : Profile)
    (code : Ticket → Ticket → ℕ → B) (P : Ticket → (B → ℕ) → ℚ)
    (nn : ∀ x h, 0 ≤ P x h)
    (upper : ∀ x (y : Bucket n), ∀ r ∈ endSet k x y j p,
      tightCost k x y j p r ≤ P x (freq (fun i => code x (y i) (r i)))) :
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
  exact sum_le_sum fun r h => (tightStep h).1.trans (upper x y r h)

theorem tightMultiset (k : Fin 3) (hn : 0<n) (hj : j<44) (p : Profile)
    (code : Ticket → Ticket → ℕ → B) (P : Ticket → (B → ℕ) → ℚ)
    (nn : ∀ x h, 0 ≤ P x h)
    (upper : ∀ x (y : Bucket n), ∀ r ∈ endSet k x y j p,
      tightCost k x y j p r ≤ P x (freq (fun i => code x (y i) (r i))))
    (rate : Ticket → B → ℚ)
    (up : ∀ x v, avg (wordMultiplicity k x j (code x) v) ≤ rate x v) :
    census k hn hj p ≤ Load.unitCap k * avg (fun x =>
      ∑ h ∈ bins n B, P x h * multinomialWeight n h (rate x)) := by
  refine le_trans (tightHistogram k hn hj p code P nn upper) ?_
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  apply avgMono
  intro x
  apply sum_le_sum
  intro h m
  apply countPrice n h m _ (nn x h) _ _ _ (up x)
  intro v
  exact div_nonneg (sum_nonneg (fun y _ => Nat.cast_nonneg _)) (Nat.cast_nonneg _)
#print axioms tightMultiset
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
