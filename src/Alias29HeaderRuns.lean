import Alias29HeaderLow
namespace Alias29.Header
open Finset
variable {q : ℕ} {s : Stream q}
attribute [local irreducible] alive lost hit
def shift (L : Finset ℕ) := L.image (· + 1)
def runs (L : Finset ℕ) := L \ shift L
def inside (L : Finset ℕ) := L ∩ shift L
def fringe (L : Finset ℕ) := runs L ∪ (shift L \ L)

theorem shift_card (L : Finset ℕ) : (shift L).card = L.card :=
  card_image_of_injective L (fun _ _ h => Nat.add_right_cancel h)

theorem shift_mem {L : Finset ℕ} {i : ℕ} :
    i ∈ shift L ↔ i ≠ 0 ∧ i-1 ∈ L := by
  rw [shift,mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    simp [hx]
  · rintro ⟨h,hx⟩
    exact ⟨_,hx,by omega⟩

theorem run_mem {L : Finset ℕ} {i : ℕ} :
    i ∈ runs L ↔ i ∈ L ∧ (i=0 ∨ i-1 ∉ L) := by
  rw [runs,mem_sdiff,shift_mem]
  by_cases h : i = 0 <;> simp [h]

theorem inside_card (L : Finset ℕ) :
    (inside L).card + (runs L).card = L.card := by
  rw [inside,runs,Nat.add_comm,card_sdiff_add_card_inter]

theorem fringe_card (L : Finset ℕ) :
    (fringe L).card = 2*(runs L).card := by
  have hs := shift_card L
  have hi := inside_card L
  have ht := card_sdiff_add_card_inter (shift L) L
  rw [inter_comm] at ht
  unfold inside at hi
  have hd : Disjoint (runs L) (shift L \ L) := by
    exact disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp h').2 (run_mem.mp h).1)
  rw [fringe,card_union_of_disjoint hd]
  omega

theorem split_runs (L : Finset ℕ) : runs (children L) = (runs L).image (2*·) := by
  ext i
  rw [run_mem,children_mem,children_mem,mem_image]
  constructor
  · rintro ⟨h,h'⟩
    have he : 2*(i/2) = i := by
      by_contra hn
      have e : (i-1)/2 = i/2 := by omega
      exact (h'.resolve_left (by omega)) (e.symm ▸ h)
    refine ⟨_,run_mem.mpr ⟨h,?_⟩,he⟩
    rw [show i/2-1=(i-1)/2 by omega]
    exact h'.imp_left (by omega)
  · rintro ⟨x,hx,rfl⟩
    rw [show 2*x/2=x by omega, show (2*x-1)/2=x-1 by omega]
    simpa using run_mem.mp hx

def expandAt (L : Finset ℕ) : ℕ → Finset ℕ
  | 0 => L
  | n+1 => children (expandAt L n)

theorem expansion (L : Finset ℕ) (n : ℕ) :
    (expandAt L n).card = L.card * 2^n ∧
    (runs (expandAt L n)).card = (runs L).card := by
  induction n with
  | zero => simp [expandAt]
  | succ n ih =>
    rw [expandAt, children_card, split_runs, card_image_of_injective _ (fun _ _ h => by omega),
      ih.1, ih.2, Nat.pow_succ,Nat.mul_comm 2, Nat.mul_assoc]
    exact ⟨rfl,rfl⟩

theorem covers (s : Stream q) (j n : ℕ) :
    alive s (j+n) ⊆ expandAt (alive s j) n := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    intro y hy
    rw [expandAt,children_mem]
    exact ih ((step s).mp hy).1

theorem pattern_runs {U : ℕ} (hr : Rooted s U) (hu : U ≤ 64) :
    (runs (alive s 5)).card = ∑ i ∈ range 17, startRun (hot s) i := by
  let f := fun i => hot s ((i+1)/2)
  have eq : runs (alive s 5) = (range 32).filter (fun i => f i = 0 ∧ (i = 0 ∨ f (i-1) = 1)) := by
    ext i
    rw [run_mem, pattern s hr hu, pattern s hr hu, mem_filter, mem_range]
    change (i < 32 ∧ f i = 0) ∧ (i = 0 ∨ ¬(i-1 < 32 ∧ f (i-1) = 0)) ↔ _
    have : f (i-1) = 0 ∨ f (i-1) = 1 := by unfold f hot; split <;> simp
    omega
  rw [eq, ← runs32]
  have h (L : Finset ℕ) : L.card = ∑ _i ∈ L, (1:ℕ) := by simp
  rw [h, sum_filter]
  rfl

theorem key_counts (L : Finset ℕ) (n : ℕ) :
    (inside (expandAt L n)).card = L.card*2^n - (runs L).card ∧
    (fringe (expandAt L n)).card = 2*(runs L).card := by
  have e := expansion L n
  have h := inside_card (expandAt L n)
  rw [fringe_card]
  omega

def marked (s : Stream q) (j : ℕ) (L : Finset ℕ) :=
  L.filter (fun i => key s j i ∈ s.V j)

theorem marked_total (s : Stream q) (j : ℕ) (L : Finset ℕ) :
    (marked s j L).card + (marked s j (shift L)).card =
    2*(marked s j (inside L)).card + (marked s j (fringe L)).card := by
  have h : marked s j (fringe L) =
      (marked s j L \ marked s j (shift L)) ∪ (marked s j (shift L) \ marked s j L) := by
    ext
    simp only [marked, fringe, runs, mem_filter, mem_union, mem_sdiff]
    tauto
  have e : marked s j (inside L) = marked s j L ∩ marked s j (shift L) := by
    ext
    simp only [marked, inside, mem_inter, mem_filter]
    tauto
  have dis : ∀ x y : Finset ℕ, Disjoint (x \ y) (y \ x) :=
    fun _ _ => disjoint_left.mpr (fun _ m n => (mem_sdiff.mp m).2 (mem_sdiff.mp n).1)
  rw [h,e,card_union_of_disjoint (dis _ _)]
  have p := card_sdiff_add_card_inter (marked s j L) (marked s j (shift L))
  have r := card_sdiff_add_card_inter (marked s j (shift L)) (marked s j L)
  rw [inter_comm] at r
  omega

theorem marked_bound (s : Stream q) (j : ℕ) (L : Finset ℕ)
    (hl : alive s j ⊆ L) (hj : j ≤ 10) :
    (lost s j).card ≤ 2*(marked s j (inside L)).card + (marked s j (fringe L)).card := by
  rw [← marked_total]
  let A := (marked s j L).image (fun x => 2*x)
  let B := (marked s j (shift L)).image (fun x => 2*x-1)
  have h : lost s j ⊆ A ∪ B := by
    intro y hy
    unfold lost at hy
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hy
    have hy' := children_mem.mp h1
    have hcut : cut s j y := by
      by_contra hn
      exact h2 ((step s).mpr ⟨hy',hn⟩)
    unfold cut at hcut
    rw [if_pos (by omega)] at hcut
    apply mem_union.mpr
    by_cases e : (y+1)/2=y/2
    · left
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨e.symm ▸ hl hy', hcut⟩,by omega⟩
    · right
      have hh : (y+1)/2 ∈ shift L := mem_image.mpr ⟨_,hl hy',by omega⟩
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨hh,hcut⟩,by omega⟩
  exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))

end Alias29.Header

-- rss41003
