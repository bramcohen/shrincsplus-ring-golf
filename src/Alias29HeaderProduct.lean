import Alias29HeaderDraw
import Mathlib.Data.Fintype.CardEmbedding
namespace Alias29.Header.Price
open Finset
noncomputable section
set_option maxHeartbeats 900000

variable {Ω A : Type} [Fintype Ω] [DecidableEq Ω] [Fintype A] {q : ℕ}
def iid (p : Ω → ℝ) (v : Fin q → Ω) := ∏ i, p (v i)

theorem markov (p : Ω → ℝ) (hp : ∀ i, 0 ≤ p i)
    (S : Finset (Fin q → Ω)) (F : Fin q → Ω → ℝ) (hn : ∀ i x, 0 ≤ F i x)
    (y : ℝ) (h : ∀ v ∈ S, y ≤ ∏ i, F i (v i)) :
    (∑ v ∈ S, iid p v)*y ≤ ∏ i, ∑ x, p x * F i x := by
  rw [sum_mul,Fintype.prod_sum (κ:=fun _ => Ω) (fun i x => p x * F i x)]
  refine le_trans (b:=∑ v ∈ S, ∏ i, p (v i) * F i (v i)) ?_ ?_
  · apply sum_le_sum
    intro v hv
    rw [prod_mul_distrib]
    exact mul_le_mul_of_nonneg_left (h v hv) (prod_nonneg (fun _ _ => hp _))
  · exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => prod_nonneg (fun i _ => mul_nonneg (hp _) (hn i _)))

def used (f : A ↪ Fin q) := univ.image f
theorem used_card (f : A ↪ Fin q) : (used f).card = Fintype.card A := by
  rw [used,card_image_of_injective _ f.injective,card_univ]
theorem free_card (f : A ↪ Fin q) : (univ \ used f).card = q - Fintype.card A := by
  rw [card_sdiff_of_subset (subset_univ _),used_card,card_univ,Fintype.card_fin]

theorem assigned (p : Ω → ℝ) (hp : ∀ i, 0 ≤ p i)
    (S : Finset (Fin q → Ω)) (f : A ↪ Fin q) (Z : A → Finset Ω)
    (H : Ω → ℝ) (hn : ∀ i, 0 ≤ H i) (y : ℝ)
    (h : ∀ v ∈ S, (∀ a, v (f a) ∈ Z a) ∧ y ≤ ∏ i ∈ univ \ used f, H (v i)) :
    (∑ v ∈ S, iid p v)*y ≤
      (∏ a, mass p (Z a)) * (∑ x, p x * H x)^(q-Fintype.card A) := by
  have inv : ∀ i ∈ used f, ∃ a, f a = i := by
    intro i hi
    simpa [used] using hi
  let F := fun i x => if hi : i ∈ used f then
      (if x ∈ Z (Classical.choose (inv i hi)) then (1:ℝ) else 0) else H x
  have hf (a : A) (x : Ω) : F (f a) x = if x ∈ Z a then 1 else 0 := by
    have h1 : f a ∈ used f := mem_image.mpr ⟨a,mem_univ _,rfl⟩
    dsimp [F]
    rw [dif_pos h1,f.injective (Classical.choose_spec (inv (f a) h1))]
  have hg (i : Fin q) (hi : i ∈ univ \ used f) : F i = H := by
    funext x; exact dif_neg (mem_sdiff.mp hi).2
  have cut (g : Fin q → ℝ) :
      (∏ i, g i) = (∏ a, g (f a)) * (∏ i ∈ univ \ used f, g i) := by
    rw [← prod_sdiff (f:=g) (subset_univ (used f)),mul_comm,used,prod_image f.injective.injOn]
  apply le_trans (markov p hp S F (fun i x => by
    dsimp [F];split_ifs <;> first | exact hn _ | norm_num) y ?_)
  · rw [cut,← free_card f,← prod_const]
    apply le_of_eq
    congr 1
    · apply prod_congr rfl
      intro a _
      simp_rw [hf,ind,mul_one]
    · apply prod_congr rfl
      intro i hi
      rw [hg i hi]
  · intro v hv
    obtain ⟨h1,h2⟩ := h v hv
    rw [cut]
    simp_rw [hf,if_pos (h1 _),prod_const_one,one_mul]
    refine h2.trans_eq (prod_congr rfl ?_)
    exact fun i hi => (congrFun (hg i hi) _).symm

theorem assign_union (p : Ω → ℝ) (hp : ∀ i, 0 ≤ p i)
    (S : Finset (Fin q → Ω)) (Z : A → Finset Ω)
    (H : Ω → ℝ) (hn : ∀ i, 0 ≤ H i) (y : ℝ) (hy : 0 ≤ y)
    (h : ∀ v ∈ S, ∃ f : A ↪ Fin q,
      (∀ a, v (f a) ∈ Z a) ∧ y ≤ ∏ i ∈ univ \ used f, H (v i)) :
    (∑ v ∈ S, iid p v)*y ≤
      (q.descFactorial (Fintype.card A):ℝ) *
      ((∏ a, mass p (Z a)) * (∑ x, p x * H x)^(q-Fintype.card A)) := by
  classical
  let E := fun f : A ↪ Fin q => S.filter (fun v =>
    (∀ a, v (f a) ∈ Z a) ∧ y ≤ ∏ i ∈ univ \ used f, H (v i))
  have he : S = univ.biUnion E := by
    ext v
    constructor
    · intro hv
      obtain ⟨f,hf⟩ := h v hv
      exact mem_biUnion.mpr ⟨f,mem_univ _,mem_filter.mpr ⟨hv,hf⟩⟩
    · intro hv
      obtain ⟨_,_,hv⟩ := mem_biUnion.mp hv
      exact (mem_filter.mp hv).1
  rw [he]
  refine (mul_le_mul_of_nonneg_right (covering E univ (iid p)
    (fun v => prod_nonneg (fun _ _ => hp _))) hy).trans ?_
  rw [sum_mul]
  have hl := sum_le_sum (s:=univ) (fun f _ => assigned p hp (E f) f Z H hn y
    (fun _ m => (mem_filter.mp m).2))
  rw [sum_const, nsmul_eq_mul,card_univ,Fintype.card_embedding_eq,Fintype.card_fin] at hl
  exact hl
end
end Alias29.Header.Price
