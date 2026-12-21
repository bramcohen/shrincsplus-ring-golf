import PairShape
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
open ShrincsGolfCandidate.CodeW Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
def hit (u v : Guard) := ∑ g : Guard, if passesGuard ((finTwoArrowEquiv Guard).symm (u,v)) g then (1:ℕ) else 0
theorem asBits (r s : Fin 4) (x y : Rank) :
    hit (r,x) (s,y) = amount (bits (digitsOf 14 x.val)) (bits (digitsOf 14 y.val)) r s := by
  rw [hit,Fintype.sum_prod_type,sum_comm,←packed]
  apply sum_congr rfl
  intro t _
  rw [←shape]
  apply sum_congr rfl
  intro l _
  unfold accepted
  have eq : passesGuard ((finTwoArrowEquiv Guard).symm ((r,x),(s,y))) (l,t) ↔
      ∀ d < 3, localTest (digitsOf 14 t.val) (digitsOf 14 x.val) l.val r.val d ∨
        localTest (digitsOf 14 t.val) (digitsOf 14 y.val) l.val s.val d := by
    simp only [passesGuard,Fin.exists_fin_two,view]
    rfl
  split <;> split <;> first | rfl | tauto
theorem rated (u v : Guard) :
    ratio ((finTwoArrowEquiv Guard).symm (u,v)) = (hit u v : ℚ)/1020 := by
  unfold ratio umean hit
  rw [size]
  simp
theorem combined :
    (∑ u : Guard, ∑ v : Guard, (hit u v)^2) = 4 * value := by
  simp only [Fintype.sum_prod_type]
  change (∑ r : Fin 4, ∑ x : Rank, ∑ s : Fin 4, ∑ y : Rank, (hit (r,x) (s,y))^2) = _
  simp only [asBits]
  rw [sum_comm]
  simp_rw [show ∀ x : Rank, ∀ r : Fin 4,
    (∑ s : Fin 4, ∑ y : Rank, (amount (bits (digitsOf 14 x.val)) (bits (digitsOf 14 y.val)) r s)^2) =
    ∑ y : Rank, ∑ s : Fin 4, (amount (bits (digitsOf 14 x.val)) (bits (digitsOf 14 y.val)) r s)^2 from fun _ _ => sum_comm]
  simp_rw [show ∀ x : Rank,
    (∑ r : Fin 4, ∑ y : Rank, ∑ s : Fin 4, (amount (bits (digitsOf 14 x.val)) (bits (digitsOf 14 y.val)) r s)^2) =
    ∑ y : Rank, ∑ r : Fin 4, ∑ s : Fin 4, (amount (bits (digitsOf 14 x.val)) (bits (digitsOf 14 y.val)) r s)^2 from fun _ => sum_comm]
  simp_rw [sumLeaves]
  have key : ∀ (F : Rank → Rank → ℕ) (V : ℕ), (∑ x : Rank, ∑ y : Rank, F x y) = V →
      (∑ x : Rank, ∑ y : Rank, 4 * F x y) = 4 * V := by
    intro F V h
    subst h
    simp_rw [mul_sum]
  apply key
  rw [rankWeight (fun x => ∑ y : Rank, score (bits x) (bits (digitsOf 14 y.val)))]
  simp_rw [show ∀ x : Word, (∑ y : Rank, score (bits x) (bits (digitsOf 14 y.val))) =
      (wr.map fun q => q.2 * score (bits x) (bits q.1)).sum from fun x => rankWeight (fun y => score (bits x) (bits y))]
  simp [value,table,List.map_map,Function.comp_def]
theorem lawTwo : law 2 (fun r => r^2) = 4*2651667479/1020^4 := by
  unfold law
  rw [←umean_equiv (finTwoArrowEquiv Guard).symm]
  unfold umean
  rw [Fintype.card_prod,size,Fintype.sum_prod_type]
  simp only [rated,div_pow,←sum_div,←Nat.cast_pow,←Nat.cast_sum,combined,checked]
  norm_num
#print axioms lawTwo
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
