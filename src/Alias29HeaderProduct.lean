import Alias29HeaderSupport
import Mathlib.Data.Fintype.CardEmbedding
namespace Alias29.Header.Price
open Finset
noncomputable section
set_option maxHeartbeats 900000
section
variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {q : ℕ} (s : Stream q)
attribute [local irreducible] alive hit
set_option maxHeartbeats 1200000

structure Draw (Ω : Type) where
  p : Ω → ℝ
  ok : Finset Ω
  visit : Ω → ℕ → ℕ
  emit : Ω → ℕ → ℕ

variable (d : Draw Ω)
def atSet (j : ℕ) (F : Finset ℕ) :=
  univ.filter (fun i => d.visit i j ∈ F.image (key s j))
def I (k : ℕ) := atSet s d (5+k) (inside (pool s k))
def J (k : ℕ) := atSet s d (5+k) (_root_.Alias29.Header.fringe (pool s k))
def lateScore (i : Ω) :=
  (if i ∈ atSet s d 10 (keys10 s) then 2*weight q 6 else 0) +
  ∑ k ∈ range 5, weight q (7+k)*(points s (6+(k+1)) (d.emit i (11+(k+1)))).card

structure Law (u : ℕ) : Prop where
  pos : ∀ i, 0 ≤ d.p i
  prob : ∑ i, d.p i = 1
  safe : mass d.p d.ok ≤ (((u-1:ℕ):ℝ)/u)
  posKey : ∀ j, 4 ≤ j → j ≤ 10 → ∀ c ≤ 2^j,
    mass d.p (univ.filter fun i => d.visit i j = key s j c) ≤ 1/2048
  posEmit : ∀ k < 5, ∀ z : ℕ,
    mass d.p (univ.filter fun i => d.emit i (11+(k+1)) = z) ≤ 1/2048
  emitRange : ∀ i k, k < 5 → d.emit i (11+(k+1)) < 2049

variable {s d} {u : ℕ} (a : Law s d u)
omit [Fintype Ω] in theorem covering {A : Type} (L : A → Finset Ω) (F : Finset A)
    (p : Ω → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (∑ i ∈ F.biUnion L,p i) ≤ ∑ z ∈ F, ∑ i ∈ L z, p i := by
  have sub (z : A) (hz : z ∈ F) : L z ⊆ F.biUnion L :=
    fun i hi => mem_biUnion.mpr ⟨z,hz,hi⟩
  have ht : ∑ z ∈ F, ∑ i ∈ L z, p i =
      ∑ z ∈ F, ∑ i ∈ F.biUnion L, if i ∈ L z then p i else 0 := by
    apply sum_congr rfl
    intro z hz
    rw [sum_ite_mem,inter_eq_right.mpr (sub z hz)]
  rw [ht,sum_comm]
  apply sum_le_sum
  intro i hi
  obtain ⟨z,hz,h⟩ := mem_biUnion.mp hi
  exact le_trans (if_pos h : (if i ∈ L z then p i else 0) = _).ge
    (single_le_sum (f:=fun z => if i ∈ L z then p i else 0)
      (fun _ _ => by split <;> first | exact hp _ | exact le_rfl) hz)

include a
theorem union_mass {j : ℕ} (hl : 4 ≤ j) (hj : j ≤ 10)
    (F : Finset ℕ) (h : ∀ x ∈ F, x ≤ 2^j) :
    mass d.p (atSet s d j F) ≤ F.card/ (2048:ℝ) := by
  let L := fun z => univ.filter fun i => d.visit i j = key s j z
  have cover : atSet s d j F = F.biUnion L := by
    ext i
    simp only [atSet,mem_filter,mem_image,mem_univ,true_and,mem_biUnion,L]
    exact exists_congr (fun z => and_congr_right (fun _ => eq_comm))
  rw [cover,mass]
  refine (covering L F d.p a.pos).trans ?_
  have z : ∑ _i ∈ F, (1:ℝ)/2048 = F.card/(2048:ℝ) := by simp [div_eq_mul_inv]
  rw [← z]
  exact sum_le_sum (fun i hi => a.posKey j hl hj _ (h i hi))

theorem key_mass (k : ℕ) (hk : k < 5) :
    let r := (runs (alive s 5)).card
    let b := (alive s 5).card
    r ≤ b*2^k ∧ mass d.p (I s d k) ≤ ((b*2^k-r:ℕ):ℝ)/2048 ∧
      mass d.p (J s d k) ≤ (↑(2*r):ℝ)/2048 := by
  intro r b
  obtain ⟨a1,a2⟩ := key_counts (alive s 5) k
  have he := inside_card (expandAt (alive s 5) k)
  have hu := expansion (alive s 5) k
  refine ⟨by unfold r b; omega,?_,?_⟩
  · unfold b r I pool
    rw [← a1]
    exact union_mass a (by omega) (by omega) _ (fun _ h =>
      site_range (mem_union.mpr (.inl (mem_inter.mp h).1)))
  · unfold r J pool
    rw [← a2]
    apply union_mass a (by omega) (by omega)
    intro x hx
    apply site_range
    rcases mem_union.mp hx with h|h
    · exact mem_union.mpr (.inl (run_mem.mp h).1)
    · exact mem_union.mpr (.inr (mem_sdiff.mp h).1)

theorem emit_mass {k : ℕ} (hk : k < 5) :
    (∑ i, d.p i * ((points s (6+(k+1)) (d.emit i (11+(k+1)))).card:ℝ)) ≤
      (↑((alive s 5).card*2^(k+7)):ℝ)/2048 := by
  let N (z : ℕ) : ℝ := (points s (6+(k+1)) z).card
  let F := fun z => univ.filter fun i => d.emit i (11+(k+1)) = z
  have e (i : Ω) : d.p i * N (d.emit i (11+(k+1))) =
      ∑ z ∈ range 2049, d.p i * (if i ∈ F z then N z else 0) := by
    simp [F,sum_ite_eq,mem_range,a.emitRange i k hk]
  change (∑ i, d.p i * N (d.emit i (11+(k+1)))) ≤ _
  simp_rw [e]
  rw [sum_comm, show k+7=6+(k+1) by omega, ← total_points s, Nat.cast_sum,div_eq_mul_inv,sum_mul]
  apply sum_le_sum
  intro z _
  rw [ind]
  refine (mul_le_mul_of_nonneg_right (a.posEmit k hk z) (show 0 ≤ N z by unfold N; positivity)).trans_eq ?_
  unfold N
  ring

theorem expected :
    (∑ i, d.p i * (lateScore s d i:ℝ)) ≤ (m q (alive s 5).card:ℝ)/2048 := by
  unfold lateScore
  simp only [Nat.cast_add,Nat.cast_ite,Nat.cast_zero,Nat.cast_sum,mul_add,
    sum_add_distrib,ind,mul_sum]
  rw [sum_comm,means,Nat.cast_add,add_div,Nat.cast_sum,div_eq_mul_inv (∑ _ ∈ range 5, _),sum_mul]
  apply add_le_add
  · have h := union_mass a (j:=10) (by decide) (by decide) (keys10 s)
      (fun _ hh => site_range (n:=5) hh)
    have hc := Nat.cast_le (α:=ℝ) |>.mpr (count10 s)
    refine (mul_le_mul_of_nonneg_right (h.trans (div_le_div_of_nonneg_right hc
      (by norm_num))) (Nat.cast_nonneg _)).trans_eq ?_
    push_cast
    ring
  · apply sum_le_sum
    intro k hk
    simp only [Nat.cast_mul]
    simp_rw [mul_left_comm (d.p _) (weight q (7+k):ℝ), ← mul_sum]
    have h := emit_mass a (mem_range.mp hk)
    refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_eq ?_
    push_cast
    ring

omit a in theorem cap (s : Stream q) (d : Draw Ω) (i : Ω) :
    lateScore s d i ≤ lim q (alive s 5).card := by
  rw [lateScore,lim,scale,Nat.add_comm (lateCap _ _)]
  apply Nat.add_le_add (by split <;> omega)
  apply sum_le_sum
  intro k hk
  have h := mem_range.mp hk
  apply Nat.mul_le_mul_left
  exact le_min (point_bound s (by omega) _) (overall_bound s (k+1) _)

def envelope (s : Stream q) (d : Draw Ω) (t : ℕ) (i : Ω) :=
  if i ∈ d.ok then
    base q t^lateScore s d i + ∑ k ∈ range 5, correction (base q t) q
      (alive s 5).card (I s d) (J s d) k i
  else 0

omit a in theorem hasRun (s : Stream q) (hb : 0 < (alive s 5).card) :
    1 ≤ (runs (alive s 5)).card := by
  have he := card_pos.mp hb
  apply card_pos.mpr
  refine ⟨_,run_mem.mpr ⟨(alive s 5).min'_mem he,?_⟩⟩
  by_cases h : (alive s 5).min' he = 0
  · exact .inl h
  · right
    intro hm
    have := min'_le _ _ hm
    omega

theorem one_draw (t : ℕ) (hq : q ≤ 78) (hu : u ∣ R) (hu' : 0 < u)
    (hb : 0 < (alive s 5).card) :
    (∑ i, d.p i * envelope s d t i) ≤ (B q u (alive s 5).card t:ℝ)/R :=
  single hq (hasRun s hb) hu hu' _ a.pos _ _ _ _ _ (key_mass a) a.safe (cap s d)
    (expected a) (fun _ => le_rfl)
end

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
