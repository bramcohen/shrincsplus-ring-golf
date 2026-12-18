import Alias29HeaderSupport
namespace Alias29.Header.Price
open Finset
noncomputable section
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
end Alias29.Header.Price
