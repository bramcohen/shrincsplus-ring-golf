import Alias29MarkRowsProof
namespace Short2755.Primary.RootGame.Alias29.Paths
open _root_.Alias29 _root_.Alias29.Transform _root_.Alias29.CDF _root_.Alias29.Radix Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 2048
variable {H : Type} [Fintype H] [DecidableEq H]
variable (b start d k a c : ℕ) (e : H ≃ Groups k a c)
local notation "L" => (fun j => profiles start 2 k a c (e j))

theorem markLink (hs : start ≤ 4) (hd : d ∈ Set.Icc 1 4) (v : ℕ) :
    FastRows.markValue b start d k a c v =
    (pack v (weight b L d) (continuing b L) : ℤ) := by
  rw [← markedPack]
  simp only [FastRows.markValue,totalFast,capFast,diffFast,mul_ok,gridValue,cube,
    _root_.Alias29.Transform.total_eq]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy =>
    sum_congr rfl fun z hz => sum_congr rfl fun w hw => ?_
  simp only [Finset.mem_range] at hx hy hz hw
  have h (i : Fin 4) : tuple4 x y z w i ≤ cap b+1 := by
    fin_cases i
    · exact Nat.le_of_lt_succ hx
    · exact Nat.le_of_lt_succ hy
    · exact Nat.le_of_lt_succ hz
    · exact Nat.le_of_lt_succ hw
  rw [Fintype.prod_equiv e _ (fun i => markedList b v d (tuple4 x y z w) (profiles start 2 k a c i))
    (fun _ => rfl),Fintype.prod_sum_type,Fintype.prod_sum_type]
  simp only [profiles,Sum.elim_inl,Sum.elim_inr,prod_const,card_univ,Fintype.card_fin,
    quickEq,markC_ok d hd,markA_ok start d hs hd,markB_ok start d hs hd,markedList,
    fun l => fastList_eq b v x y z w l h,mul_assoc]
theorem markDecoded (hs : start ≤ 4) (hd : d ∈ Set.Icc 1 4) (ht : k+a+c ≤ 6)
    (u : ℕ) (hu : u ≤ 6) :
    unpack base (FastRows.markValue b start d k a c FastRows.base).toNat u =
      atDegree (weight b L d) (continuing b L) u := by
  have hsize : Fintype.card H ≤ 6 := by
    rw [Fintype.card_congr e]
    simp only [Groups,Fintype.card_sum,Fintype.card_fin]
    omega
  rw [markLink b start d k a c e hs hd,Int.toNat_natCast,show FastRows.base = base by rfl]
  refine recover base _ _ 7 ?_ ?_ u (by omega)
  · intro s
    refine lt_of_le_of_lt (b:=∑ _ : H, 1) ?_ (by simp; omega)
    exact sum_le_sum fun j _ => properProfiles start 2 k a c hs (by omega) (e j) _ (List.get_mem _ _)
  have mx (j : H) : (∑ z, copiesAt b L j z) ≤ 262144 := by
    rw [Fintype.sum_prod_type]
    have q : sumCopies (L j) = ∑ i : Fin (L j).length, ((L j).get i).copies := by
      rw [← List.toFinset_finRange,List.sum_toFinset _ (List.nodup_finRange _)]
      change _ = ((List.finRange (L j).length).map (Atom.copies ∘ (L j).get)).sum
      rw [← List.map_map,List.map_get_finRange]
      rfl
    simp only [copiesAt,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum,← q]
    exact Nat.mul_le_mul (limits b).2 (safe k a c start 2 hs (Or.inr rfl) (e j))
  have mass : (∑ s, mult b L s) ≤ 262144^6 := by
    rw [show (∑ s, mult b L s) = ∏ j, ∑ z, copiesAt b L j z from
      (Fintype.prod_sum (copiesAt b L)).symm]
    refine (prod_le_prod (fun _ _ => Nat.zero_le _) (fun j _ => mx j)).trans ?_
    rw [prod_const,card_univ]
    exact Nat.pow_le_pow_right (by decide) hsize
  refine lt_of_le_of_lt (b:=2048 * ∑ s, mult b L s) ?_
    ((Nat.mul_le_mul_left 2048 mass).trans_lt (by decide +kernel))
  rw [mul_sum]
  apply sum_le_sum
  intro s _
  unfold weight
  split
  · apply Nat.mul_le_mul_right
    unfold population Contacts.admitted
    refine (card_le_univ _).trans ?_
    rw [Fintype.card_fin]
    exact (limits b).2
  · exact Nat.zero_le _
#print axioms markDecoded
end
end Short2755.Primary.RootGame.Alias29.Paths
