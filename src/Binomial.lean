import ByOwner
namespace Short2755.Primary.Grid.Join.CoverageSplit.Rare
open ShrincsGolfCandidate.CodeW Finset
set_option maxHeartbeats 5000000
noncomputable section
variable {A : Type} [Fintype A] [Nonempty A] {q : ℕ}
def hits (f : A → ℕ) (j : ℕ) (H : Fin q → A) :=
  univ.filter fun i => f (H i) = j

omit [Nonempty A] in
theorem independent (w : Fin q → A → ℚ) :
    umean (Fin q → A) (fun H => ∏ i, w i (H i)) = ∏ i, umean A (w i) := by
  unfold umean
  rw [prod_div_distrib,Fintype.prod_sum w,prod_const,card_univ,Fintype.card_fun,Nat.cast_pow]

def factor (f : A → ℕ) (j : ℕ) (s : Finset (Fin q)) (i : Fin q) (a : A) : ℚ :=
  if i ∈ s then if f a = j then 1 else 0 else 1

theorem tail (f : A → ℕ) (j k : ℕ)
    (cap : umean A (fun x => if f x = j then 1 else 0) ≤ 9/4096) :
    umean (Fin q → A) (fun H => if k ≤ (hits f j H).card then 1 else 0) ≤
      q.choose k * (9/4096 : ℚ)^k := by
  let sets := univ.powersetCard k (α:=Fin q)
  let g := fun (s : Finset (Fin q)) (H : Fin q → A) => ∏ i, factor f j s i (H i)
  have nn : ∀ s H, 0 ≤ g s H := fun s H => prod_nonneg fun i _ => by
    unfold factor
    split_ifs <;> norm_num
  have point (H : Fin q → A) :
      (if k ≤ (hits f j H).card then (1:ℚ) else 0) ≤ ∑ s ∈ sets, g s H := by
    split
    next h =>
      obtain ⟨s,hs,he⟩ := exists_subset_card_eq h
      have hmem : s ∈ sets := mem_powersetCard.mpr ⟨subset_univ _,he⟩
      apply le_trans _ (single_le_sum (fun s _ => nn s H) hmem)
      have one : g s H = 1 := by
        apply prod_eq_one
        intro i _
        by_cases hi : i ∈ s
        · simp [factor,hi,(mem_filter.mp (hs hi)).2]
        · simp [factor,hi]
      exact one.ge
    exact sum_nonneg fun s _ => nn s H
  apply (umean_mono point).trans
  rw [umean_sum]
  have card : sets.card = q.choose k := by simp [sets]
  rw [←card,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro s hs
  unfold g
  rw [independent]
  have he : s.card = k := (mem_powersetCard.mp hs).2
  have eq : (∏ i : Fin q, if i ∈ s then (9/4096 : ℚ) else 1) = (9/4096 : ℚ)^k := by
    rw [prod_ite]
    simp [he,div_pow]
  rw [←eq]
  apply prod_le_prod
  · intro i _
    apply umean_nonneg
    intro x
    unfold factor
    split_ifs <;> norm_num
  intro i _
  change umean A (fun x => factor f j s i x) ≤ _
  by_cases hi : i ∈ s
  · simpa only [factor,hi,if_true] using cap
  · simp [factor,hi,umean_const]
#print axioms tail
end
end Short2755.Primary.Grid.Join.CoverageSplit.Rare
