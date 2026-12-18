import Uniform2754OutsideTripleInteriorWeighted
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
open Finset Contacts Batch Tensor
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 22000
variable {n j t : ℕ} {k : Fin 3} {r : Ticket}

private def push (t : ℕ) (L : List (Mark n)) (i l : Fin n) : List (Mark n) :=
  ⟨t,i,0,0⟩ :: ⟨t,l,0,1⟩ :: L

private theorem pushed (t : ℕ) (L : List (Mark n)) (i l : Fin n) (a : Bucket n) :
    cost k r (push t L i l) a =
      if At k t r (0,0) (a i) ∧ At k t r (0,1) (a l) then cost k r L a else 0 := by
  simp only [cost,push,holds,List.forall_mem_cons]
  by_cases u : At k t r (0,0) (a i) <;> by_cases v : At k t r (0,1) (a l) <;>
    simp only [u,v,true_and,false_and,and_false,if_false,if_true] <;> exact (show Masks.ind False = 0 by simp [Masks.ind])

private theorem rot {A I : Type} [Fintype A] [Fintype I] (F : I → I → A → ℚ) :
    (∑ i, ∑ l, ∑ a, F i l a) = ∑ a, ∑ i, ∑ l, F i l a := by
  calc
    _ = ∑ i, ∑ a, ∑ l, F i l a := sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

private theorem indPos (p : Prop) : 0 ≤ Masks.ind p := by unfold Masks.ind;split <;> norm_num

private theorem child {I : Type} [Fintype I] (p q : Prop) (j : ℚ) (f : I → I → ℚ)
    (nn : ∀ i l, 0 ≤ f i l) (hh : p → q ∧ ∃ i l, j = f i l) :
    @ite ℚ p (Classical.propDecidable _) j 0 ≤
      ∑ i, ∑ l, @ite ℚ q (Classical.propDecidable _) (f i l) 0 := by
  by_cases e : p
  · obtain ⟨h,i,l,eq⟩ := hh e
    simp only [if_pos e,if_pos h,eq]
    exact le_trans (single_le_sum (fun l _ => nn i l) (mem_univ l))
      (single_le_sum (fun i _ => sum_nonneg (fun l _ => nn i l)) (mem_univ i))
  simp only [if_neg e]
  exact sum_nonneg fun i _ => sum_nonneg fun l _ => ite_nonneg (nn i l) le_rfl

private theorem pushCost (W : Bucket n → ℚ) (t : ℕ) (L : List (Mark n)) (i l : Fin n) (a : Bucket n) :
    weightedCost k r W (push t L i l) a =
      if At k t r (0,0) (a i) ∧ At k t r (0,1) (a l) then weightedCost k r W L a else 0 := by
  unfold weightedCost
  rw [pushed,mul_ite,mul_zero]

private theorem expand (W : Bucket n → ℚ) (nn : ∀ a, 0 ≤ W a) (lt : t<j) (L : List (Mark n)) (T : List ℕ) :
    mass (weightedCost k r W L) (fun a => deepAt j k n a r ∧ ∀ u∈ t::T, repair u k n a r) ≤
      ∑ i, ∑ l, mass (weightedCost k r W (push t L i l))
        (fun a => deepAt j k n a r ∧ ∀ u∈ T, repair u k n a r) := by
  unfold mass
  rw [rot]
  apply sum_le_sum
  intro a _
  refine child _ _ _ (fun i l => weightedCost k r W (push t L i l) a) (fun _ _ => mul_nonneg (nn a) (indPos _)) ?_
  intro e
  obtain ⟨i,l,_,u,v⟩ := pairHit e.1 lt (e.2 t (by simp))
  exact ⟨⟨e.1,fun u hu => e.2 u (List.mem_cons_of_mem t hu)⟩,i,l,by rw [pushCost,if_pos ⟨u,v⟩]⟩

/-- Descending repair times are eliminated one at a time. At each step the
two mandatory helpers stay marked for every earlier conditional estimate. -/
theorem variableFee (ρ : ℕ → ℚ) (pos : ∀ t, 0 ≤ ρ t) (hj : j≤27) (_hn : n≤28)
    (W : Bucket n → ℚ) (nn : ∀ a, 0 ≤ W a) (T : List ℕ)
    (step : ∀ t∈T, ∀ L : List (Mark n), (∀ m∈L, m.y ≤ 2^m.c ∧ m.u+m.c ≤ 43 ∧ t < m.u) →
      (∑ i,∑ l,∑ a, if At k t r (0,0) (a i) ∧ At k t r (0,1) (a l)
        then weightedCost k r W L a else 0) ≤ ρ t * ∑ a,weightedCost k r W L a)
    (sorted : T.Pairwise (· > ·)) (pre : ∀ t∈T, t<j)
    (L : List (Mark n)) (ok : ∀ m∈L, m.y ≤ 2^m.c ∧ m.u+m.c ≤ 43 ∧ ∀ t∈T, t < m.u) :
    mass (weightedCost k r W L) (fun a => deepAt j k n a r ∧ ∀ t∈T, repair t k n a r) ≤
      (T.map ρ).prod * ∑ a, weightedCost k r W L a := by
  induction T generalizing L with
  | nil =>
    rw [List.map_nil,List.prod_nil,one_mul]
    apply sum_le_sum
    intro a _
    split
    · exact le_rfl
    exact mul_nonneg (nn a) (indPos _)
  | cons t T ih =>
    obtain ⟨lt,st⟩ := List.pairwise_cons.mp sorted
    obtain ⟨tj,p⟩ := List.forall_mem_cons.mp pre
    have newer (m) (h : m ∈ L) := List.forall_mem_cons.mp (ok m h).2.2
    have ready (i l : Fin n) : ∀ m∈ push t L i l, m.y ≤ 2^m.c ∧ m.u+m.c ≤ 43 ∧ ∀ u∈T, u < m.u := by
      unfold push
      rw [List.forall_mem_cons,List.forall_mem_cons]
      have small : t + 0 ≤ 43 := by omega
      exact ⟨⟨Nat.zero_le _,small,lt⟩,
        ⟨le_rfl,small,lt⟩,fun m h => ⟨(ok m h).1,(ok m h).2.1,(newer m h).2⟩⟩
    apply le_trans (expand W nn tj L T)
    apply le_trans (sum_le_sum fun i _ => sum_le_sum fun l _ => ih (fun u hu => step u (List.mem_cons_of_mem t hu)) st p _ (ready i l))
    have row := step t List.mem_cons_self L (fun m h => ⟨(ok m h).1,(ok m h).2.1,(newer m h).1⟩)
    simp only [←mul_sum,List.map_cons,List.prod_cons,mul_assoc,pushCost]
    rw [mul_left_comm (ρ t)]
    exact mul_le_mul_of_nonneg_left row (List.prod_nonneg fun x hx => by
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      exact pos u)

#print axioms variableFee
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
