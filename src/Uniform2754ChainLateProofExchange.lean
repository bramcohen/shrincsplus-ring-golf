import Uniform2754ChainLateProofSimultaneous
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Paired Reentry.Paired.Forest Paths

def oldRanks (k : Fin 3) (x : Ticket) (y : Bucket n) : Ranks (Fin n) :=
  (fun b i => (draw k (y i)).2.1 b,(draw k x).2.1)

abbrev Samples (n : ℕ) := Ticket × Bucket n × Ranks (Fin n)
def exchange (k : Fin 3) (v : Samples n) : Samples n :=
  (rerank k v.1 v.2.2.2,rerankBucket k v.2.1 v.2.2,oldRanks k v.1 v.2.1)

theorem exchangeTwice (k : Fin 3) (v : Samples n) : exchange k (exchange k v) = v := by
  rcases v with ⟨x,y,z,u⟩
  simp [exchange,oldRanks,rerankBucket,rerank]
  funext i
  simp [rerankBucket,rerank]

def swapRanks (k : Fin 3) (n : ℕ) : Samples n ≃ Samples n where
  toFun := exchange k
  invFun := exchange k
  left_inv := exchangeTwice k
  right_inv := exchangeTwice k

theorem averageRanks (k : Fin 3) (f : Ticket → Bucket n → ℚ) :
    avg (fun x => avg (f x)) =
    avg (fun x => avg (fun y => avg (fun z : Ranks (Fin n) =>
      f (rerank k x z.2) (rerankBucket k y z)))) := by
  let : Nonempty (Ranks (Fin n)) :=
    ⟨fun b _ => ⟨0,(Paths.limits b.val).1⟩, fun b => ⟨0,(Paths.limits b.val).1⟩⟩
  have h := avgCongr (swapRanks k n) (fun v => f v.1 v.2.1)
  change avg (fun v : Samples n => f v.1 v.2.1) =
    avg (fun v : Samples n => f (rerank k v.1 v.2.2.2) (rerankBucket k v.2.1 v.2.2)) at h
  simp only [Samples,avgProd (A:=Ticket),
    avgProd (A:=Bucket n),avgConst (A:=Ranks (Fin n))] at h
  exact h

theorem rankCensus (k : Fin 3) (hn : 0<n) (hj : j<44) (p : Profile) :
    census k hn hj p = Load.unitCap k *
      avg (fun x => avg (fun y => avg (fun z : Ranks (Fin n) =>
        tally k hn hj p (rerank k x z.2) (rerankBucket k y z)))) := by
  rw [reprice,averageRanks k (tally k hn hj p)]

#print axioms rankCensus
theorem rankedTally (k : Fin 3) (hn : 0<n) (hj : j<44) (p : Profile)
    (x : Ticket) (y : Bucket n) (T : Finset (Fin n → ℕ))
    (M : (Fin n → ℕ) → Fin 11 → Finset Mask) (price mass : (Fin n → ℕ) → ℚ)
    (nn : ∀ r ∈ T, 0 ≤ price r)
    (cover : ∀ z : Ranks (Fin n), ∀ H ∈ overlaps k hn hj
      (rerank k x z.2) p (rerankBucket k y z),
      let r := ends k hn hj (rerank k x z.2) H
      r ∈ T ∧ (∀ b : Fin 11, 4*b.val ≤ j →
        doubles (planFor k hn hj (rerank k x z.2) H) b ∈ M r b) ∧
      affordable k (rerank k x z.2) (rerankBucket k y z) j r (price r))
    (off : ∀ r ∈ T, ∀ i, r i < j+1 → ¬together k x (y i) (r i))
    (paid : ∀ r ∈ T, ∀ q : Fin 11 → Fin n → Choice, (∀ b i, (q b i).run.valid) →
      (∀ b : Fin 11, ∀ i : Fin 4, 4*b.val+i.val ≤ j → ∀ l,
        cutEvent k x (y l) (r l) (4*b.val+i.val) = (q b l).run.atSlot i.val) →
      rankCost j q (M r) ≤ mass r) :
    avg (fun z : Ranks (Fin n) =>
      tally k hn hj p (rerank k x z.2) (rerankBucket k y z)) ≤
      ∑ r ∈ T, price r * mass r := by
  let f := fun (r : Fin n → ℕ) (z : Ranks (Fin n)) =>
    price r * Masks.ind (coveredRanks k x y j r (M r) z)
  refine le_trans (b:=avg (fun z => ∑ r ∈ T, f r z)) (avgMono ?_) ?_
  · intro z
    refine stopsUpper k hn hj _ p _ T (fun r => f r z) ?_
      (fun H m => (cover z H m).1) ?_
    · intro r h
      exact mul_nonneg (nn r h) (by unfold Masks.ind;split <;> norm_num)
    · intro H m
      obtain ⟨e,hit⟩ := mem_filter.mp m
      have mem := (mem_filter.mp e).1
      obtain ⟨_,mask,bound⟩ := cover z H m
      have ok : coveredRanks k x y j (ends k hn hj (rerank k x z.2) H)
          (M (ends k hn hj (rerank k x z.2) H)) z :=
        ⟨_,(assignedPlan k hn hj _ mem hit).2.1,mask⟩
      unfold f
      rw [Masks.ind,if_pos ok,mul_one]
      exact discount k hn hj _ mem hit _ bound
  · have swap : avg (fun z => ∑ r ∈ T, f r z) = ∑ r ∈ T, avg (f r) := by
      unfold avg
      rw [sum_comm,sum_div]
    rw [swap]
    apply sum_le_sum
    intro r hr
    obtain ⟨q,v,e,up⟩ := simultaneous k x y r hj (off r hr)
    unfold f
    rw [avgTimes]
    exact mul_le_mul_of_nonneg_left ((up (M r)).trans (paid r hr q v e)) (nn r hr)

#print axioms rankedTally
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
