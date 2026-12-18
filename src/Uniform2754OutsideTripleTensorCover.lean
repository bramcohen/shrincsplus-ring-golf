import Uniform2754OutsideTripleTensorAssignment
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Tensor
open Finset Contacts PhysicalRanks Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
variable {n m : ℕ} (k : Fin 3) (P : Ticket → Fin m → Ticket → Prop)
    (d : Fin m → ℚ) (A : Occurrence)

theorem unionBound
    (loc : ∀ r i z,localCost k (P r i) z ≤ d i * baseCost k z)
    (src : ∀ a r,A k n a r → guardEvent k n a r ∧
      ∃ v : Fin m ↪ Fin n,∀ i,P r i (a (v i))) (r : Ticket) :
    (avg fun a => Masks.ind (A k n a r)) ≤
      (n.descFactorial m:ℚ) * (∏ i,d i) * avg (fun a => Masks.ind (guardEvent k n a r)) := by
  let G := fun (a : Bucket n) (v : Fin m ↪ Fin n) =>
    Masks.ind (∀ i,P r i (a (v i))) * Masks.ind (guardEvent k n a r)
  have bound (a : Bucket n) : Masks.ind (A k n a r) ≤ ∑ v,G a v := by
    have nn (v) (_ : v ∈ univ) : 0 ≤ G a v :=
      by unfold G Masks.ind; split <;> split <;> norm_num
    by_cases e : A k n a r
    · obtain ⟨g,v,h⟩ := src a r e
      exact le_trans (by simp [G,Masks.ind,h,g,e]) (single_le_sum nn (mem_univ v))
    rw [Masks.ind,if_neg e]
    exact sum_nonneg nn
  apply (avgMono bound).trans
  rw [Partial.sumAvg8]
  apply (sum_le_sum (s:=univ) fun v _ => assignmentBound k r (P r) v d (loc r)).trans_eq
  rw [sum_const,card_univ,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin,
    nsmul_eq_mul,mul_assoc]

theorem coverPrice (hd : ∀ i,0 ≤ d i)
    (loc : ∀ r i z,localCost k (P r i) z ≤ d i * baseCost k z)
    (src : ∀ a r,A k n a r → guardEvent k n a r ∧
      ∃ v : Fin m ↪ Fin n,∀ i,P r i (a (v i))) :
    occurrenceCost A k n ≤
      (n.descFactorial m:ℚ) * (∏ i,d i) * (Load.unitCap k * guardOnly n) := by
  let C := (n.descFactorial m:ℚ) * (∏ i,d i)
  have nonneg : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun i _ => hd i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pureGuard k n) nonneg)
  have h := avgMono (unionBound k P d A loc src)
  rw [avgTimes C,Paired.swapAvg,Paired.swapAvg (fun r a => Masks.ind (guardEvent k n a r))] at h
  rw [occurrenceCost,occurrenceCost,avgTimes,avgTimes (Load.unitCap k)
    (fun a => avg (fun r => Masks.ind (guardEvent k n a r))),mul_left_comm C]
  exact mul_le_mul_of_nonneg_left h (Load.capPos _)

#print axioms coverPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Tensor
