import Uniform2754ChainLateProofPathBill
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Paired Reentry.Paired.Forest Paths

abbrev Pattern := Fin 11 → Mask
def jointMasks (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (r : Fin n → ℕ) :=
  (univ.filter (fun a : Schedule n j => pathPlan k x y r a)).image doubles

def jointPrice (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (r : Fin n → ℕ)
    (q : Fin 11 → Fin n → Choice) :=
  ∑ d ∈ jointMasks k x y j r, rankCost j q (fun b => {d b})

def jointHit (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (r : Fin n → ℕ)
    (z : Ranks (Fin n)) :=
  ∃ d ∈ jointMasks k x y j r, coveredRanks k x y j r (fun b => {d b}) z

theorem jointRank {y : Bucket n} {r : Fin n → ℕ} {p : Profile}
    (hj : j < 44) (m : r ∈ endSet k x y j p) :
    avg (fun z => Masks.ind (jointHit k x y j r z)) ≤
      jointPrice k x y j r (chooseRuns m).choose := by
  obtain ⟨a,g⟩ := (mem_filter.mp m).2.1
  obtain ⟨q,_,eq,up⟩ := simultaneous k x y r hj (fun i => (g.1 i).2.2.2)
  let f := fun (z : Ranks (Fin n)) (d : Pattern) =>
    Masks.ind (coveredRanks k x y j r (fun b => {d b}) z)
  have nn (z d) : 0 ≤ f z d := by unfold f Masks.ind;split <;> norm_num
  refine le_trans (b:=avg (fun z => ∑ d ∈ jointMasks k x y j r, f z d)) (avgMono ?_) ?_
  · intro z
    by_cases h : jointHit k x y j r z
    · rw [Masks.ind,if_pos h]
      obtain ⟨d,mem,hit⟩ := h
      have one : f z d = 1 := if_pos hit
      exact one.ge.trans (single_le_sum (fun d _ => nn z d) mem)
    · rw [Masks.ind,if_neg h]
      exact sum_nonneg (fun d _ => nn z d)
  · have swap : avg (fun z => ∑ d ∈ jointMasks k x y j r, f z d) =
        ∑ d ∈ jointMasks k x y j r, avg (fun z => f z d) := by
      unfold avg
      rw [sum_comm,sum_div]
    rw [swap]
    apply sum_le_sum
    intro d _
    exact (up (fun b => {d b})).trans_eq (sameCost eq (chooseRuns m).choose_spec _)

def jointCharge (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (p : Profile)
    (r : Fin n → ℕ) :=
  if m : r ∈ endSet k x y j p then jointPrice k x y j r (chooseRuns m).choose else 0

theorem jointTally (k : Fin 3) (hn : 0<n) (hj : j<44) (p : Profile)
    (x : Ticket) (y : Bucket n) :
    avg (fun z : Ranks (Fin n) =>
      tally k hn hj p (rerank k x z.2) (rerankBucket k y z)) ≤
      ∑ r ∈ endSet k x y j p, costAt k x y j p r * jointCharge k x y j p r := by
  let T := endSet k x y j p
  let f := fun (r : Fin n → ℕ) (z : Ranks (Fin n)) =>
    costAt k x y j p r * Masks.ind (jointHit k x y j r z)
  refine le_trans (b:=avg (fun z => ∑ r ∈ T, f r z)) (avgMono ?_) ?_
  · intro z
    have aux (H) (m : H ∈ overlaps k hn hj (rerank k x z.2) p (rerankBucket k y z)) :
        let r := ends k hn hj (rerank k x z.2) H
        r ∈ T ∧ jointHit k x y j r z ∧
          affordable k (rerank k x z.2) (rerankBucket k y z) j r (costAt k x y j p r) := by
      obtain ⟨e,hit⟩ := mem_filter.mp m
      obtain ⟨mem,label⟩ := mem_filter.mp e
      have recd := assignedPlan k hn hj _ mem hit
      have geom := pathPlanOf hj recd
      obtain ⟨b,_,g⟩ := builtFrom k hn hj _ mem
      have hy : history (representative k hn hj (rerank k x z.2) H).H (rerankBucket k y z) := by
        rw [(represents k hn hj _ mem).1]
        exact hit
      let r := ends k hn hj (rerank k x z.2) H
      have upper (i : Fin n) : r i ≤ j+1 := (geom.1 i).2.1
      have same (i : Fin n) := swapFactor k x (y i) z.2 (fun t => z.1 t i) _ hj (upper i)
      have peak := isPeak g hy
      change peakSet _ _ _ _ r _ at peak
      unfold peakSet rerankBucket at peak
      simp_rw [same] at peak
      have good : r ∈ endSet k x y j p := mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr fun i => mem_range.mpr (Nat.lt_succ_of_le (upper i)),
         ⟨_,geom⟩,_,peak,(labelByPeriod g).symm.trans label⟩
      refine ⟨good,⟨_,mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,geom⟩,rfl⟩,_,recd.2.1,fun b _ => mem_singleton_self _⟩,?_⟩
      change affordable _ _ _ _ r _
      unfold affordable netCharge rerankBucket
      simp_rw [same]
      exact (chargedEnd good).2
    refine stopsUpper k hn hj _ p _ T (fun r => f r z) ?_
      (fun H m => (aux H m).1) ?_
    · intro r h
      exact mul_nonneg (chargedEnd h).1 (by unfold Masks.ind;split <;> norm_num)
    · intro H m
      obtain ⟨e,hit⟩ := mem_filter.mp m
      obtain ⟨_,ok,bound⟩ := aux H m
      unfold f
      rw [Masks.ind,if_pos ok,mul_one]
      exact discount k hn hj _ (mem_filter.mp e).1 hit _ bound
  · have swap : avg (fun z => ∑ r ∈ T, f r z) = ∑ r ∈ T, avg (f r) := by
      unfold avg
      rw [sum_comm,sum_div]
    rw [swap]
    apply sum_le_sum
    intro r hr
    unfold f
    rw [avgTimes,jointCharge,dif_pos hr]
    exact mul_le_mul_of_nonneg_left (jointRank hj hr) (chargedEnd hr).1
#print axioms jointTally
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
