import Uniform2754ChainLateProofDpPools
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n} {a : Schedule n j}
    {r : Fin n → ℕ}
open CensusDp

def addition (C : Finset (Fin n)) (i : Fin n) : ℕ := if i ∈ C then 0 else 1

variable (C O : Finset (Fin n)) (i q : Fin n)

theorem addition_range : addition C i ∈ range 2 := by
  unfold addition
  split <;> decide

theorem addition_mem (off : i ∉ O) : i ∈ poolSet C O (addition C i) := by
  by_cases m : i ∈ C <;> simp [addition,poolSet,m,off]

theorem addition_card : (C ∪ {i}).card = C.card + addition C i := by
  rw [union_comm,singleton_union]
  by_cases m : i ∈ C
  · simp [addition,m,insert_eq_of_mem m]
  · rw [card_insert_of_notMem m,addition,if_neg m]

theorem addition_pair (ne : i ≠ q) :
    (C ∪ {i,q}).card = C.card + (addition C i + addition C q) := by
  have e : C ∪ {i,q} = (C ∪ {i}) ∪ {q} := by
    ext l
    simp [or_assoc]
  rw [e,addition_card,addition_card,add_assoc]
  simp [addition,ne.symm]

theorem addition_space (ne : i ≠ q) (oi : i ∉ O) (oq : q ∉ O) :
    (if addition C i = addition C q then 1 else 0) < (poolSet C O (addition C q)).card := by
  have mi := addition_mem C O i oi
  have mq := addition_mem C O q oq
  split
  next e =>
    rw [e] at mi
    exact one_lt_card.mpr ⟨i,mi,q,mq,ne⟩
  next => exact card_pos.mpr ⟨q,mq⟩

#print axioms addition_pair
#print axioms addition_space
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
