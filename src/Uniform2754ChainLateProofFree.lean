import Uniform2754ChainLateProofLabelEnds
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Paired Reentry.Paired.Forest Paths

def freeEnds (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (p : Profile) :=
  (Fintype.piFinset (fun i => choicesAt k x (y i) j)).filter fun r =>
    ∃ s, peakSet k x y j r s ∧ runProfile j r s = p

theorem freeCover (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (p : Profile) :
    endSet k x y j p ⊆ freeEnds k x y j p :=
  fun _ m => mem_filter.mpr ⟨supportByLabel k x y j p m,(mem_filter.mp m).2.2⟩

theorem freeRuns {y : Bucket n} {r : Fin n → ℕ} {p : Profile}
    (m : r ∈ freeEnds k x y j p) : ∃ q, matchesRow k x y r j q := by
  have off (i : Fin n) : r i < j+1 → ¬together k x (y i) (r i) :=
    (mem_filter.mp (Fintype.mem_piFinset.mp (mem_filter.mp m).1 i)).2.2.1
  choose v hv eq using fun (b : Fin 11) l => shapeAt k x (y l) (4*b.val) (r l) j (off l)
  exact ⟨fun b l => .plain (v b l),fun b i h l => eq b l i.val i.isLt h⟩

theorem nonnegTable (A : Fin 11 → Bool → Finset Mask) (w : Fin 11 → Mask → ℚ)
    (nn : ∀ b d, 0 ≤ w b d) (b : ℕ) (u : Bool) : 0 ≤ table A w b u := by
  unfold table
  generalize 11-b = t
  induction t generalizing u with
  | zero => exact zero_le_one
  | succ t ih =>
    rw [backwardTable]
    exact sum_nonneg fun d _ => mul_nonneg (nn _ _) (ih _)

def freeCost (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (p : Profile) (r : Fin n → ℕ) :=
  if h : r ∈ freeEnds k x y j p then
    netCharge k x y j r (mem_filter.mp h).2.choose *
      table (localEdges k x y j r) (oneSlotCost j (freeRuns h).choose) 0 false
  else 0

theorem freeNonneg {y : Bucket n} {r : Fin n → ℕ} {p : Profile}
    (h : r ∈ freeEnds k x y j p) : 0 ≤ freeCost k x y j p r := by
  rw [freeCost,dif_pos h]
  exact mul_nonneg (div_nonneg (prod_nonneg fun i _ => (rawPos _ _ _ _ _).le)
    (prod_nonneg fun i _ => (rawPos _ _ _ _ _).le)) (nonnegTable _ _ (slotNN _ _) _ _)

theorem freeStep {y : Bucket n} {r : Fin n → ℕ} {p : Profile}
    (h : r ∈ endSet k x y j p) :
    costAt k x y j p r * jointCharge k x y j p r ≤ freeCost k x y j p r := by
  have m := freeCover k x y j p h
  let q := (freeRuns m).choose
  let V := table (localEdges k x y j r) (oneSlotCost j q)
  have e : jointPrice k x y j r (chooseRuns h).choose = jointPrice k x y j r q :=
    sum_congr rfl fun d _ => sameCost (chooseRuns h).choose_spec (freeRuns m).choose_spec _
  have up := localTransfer k x y j r q V (fun _ => le_rfl)
    (nonnegTable _ _ (slotNN _ _)) (fun b u => (tableStep _ _ b u).ge)
  have pos := (chargedEnd h).1
  rw [jointCharge,dif_pos h,e,freeCost,dif_pos m]
  rw [costAt,dif_pos h] at pos ⊢
  exact mul_le_mul_of_nonneg_left up pos

def localBill (k : Fin 3) (n j : ℕ) (p : Profile) :=
  Load.unitCap k * avg (fun x => avg (fun y : Bucket n =>
    ∑ r ∈ freeEnds k x y j p, freeCost k x y j p r))

theorem localCensus (k : Fin 3) (hn : 0<n) (hj : j<44) (p : Profile) :
    census k hn hj p ≤ localBill k n j p := by
  refine le_trans (jointCensus k hn hj p).1 ?_
  unfold jointBill localBill
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  apply avgMono
  intro x
  apply avgMono
  intro y
  exact le_trans (sum_le_sum fun _ h => freeStep h)
    (sum_le_sum_of_subset_of_nonneg (freeCover k x y j p) (fun _ h _ => freeNonneg h))

#print axioms localCensus
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
