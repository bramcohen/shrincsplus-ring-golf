import Mathlib

/-! Fixed-weight extensions of prescribed sites. Separate the
largest weight class first so the available lower classes may
depend on the largest sites actually chosen. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

abbrev Kind := Fin 8
abbrev Counts := Kind → ℕ

variable {X : Type} (kind : X → Kind) {m J S : Finset X}

def part (m : Finset X) (i : Kind) := m.filter fun x => kind x = i
def counts (m : Finset X) (i : Kind) := (part kind m i).card

theorem part_mono (h : J ⊆ m) (i : Kind) : part kind J i ⊆ part kind m i :=
  filter_subset_filter _ h

theorem choose_bound {F : Finset (Finset X)} {d n : ℕ} (size : S.card ≤ n)
    (ok : ∀ m ∈ F, J ⊆ m ∧ m ⊆ S ∧ m.card = d) :
    F.card ≤ (n - J.card).choose (d - J.card) := by
  let g := fun m : Finset X => m \ J
  have inj : Set.InjOn g F := by
    intro a ha b hb e
    have eq := congrArg (fun r => r ∪ J) e
    simpa only [g,sdiff_union_of_subset (ok a ha).1,sdiff_union_of_subset (ok b hb).1] using eq
  have sub : F.image g ⊆ (S \ J).powersetCard (d-J.card) := by
    refine image_subset_iff.mpr fun a ha => mem_powersetCard.mpr ?_
    obtain ⟨j,s,c⟩ := ok a ha
    exact ⟨sdiff_subset_sdiff s (Subset.refl _),by unfold g; rw [card_sdiff_of_subset j,c]⟩
  by_cases h : F.Nonempty
  · obtain ⟨a,ha⟩ := h
    have js := (ok a ha).1.trans (ok a ha).2.1
    have le := card_le_card sub
    rw [card_image_of_injOn inj,card_powersetCard,card_sdiff_of_subset js] at le
    exact le.trans (Nat.choose_le_choose _ (Nat.sub_le_sub_right size _))
  simp [not_nonempty_iff_eq_empty.mp h]

def choices (N K j : Counts) (i : Kind) := (N i - j i).choose (K i - j i)

theorem product_bound {F : Finset (Finset X)} {N K : Counts} (r : Kind)
    (constant : ∀ m ∈ F, part kind m r = S)
    (legal : ∀ m ∈ F, J ⊆ m ∧ counts kind m = K)
    (available : ∀ i, i ≠ r → ∃ B : Finset X, B.card ≤ N i ∧
      ∀ m ∈ F, part kind m i ⊆ B) :
    F.card ≤ ∏ i ∈ univ.erase r, choices N K (counts kind J) i := by
  let B := fun i => F.image fun m => part kind m i
  have cap (i : Kind) (ne : i ≠ r) : (B i).card ≤ choices N K (counts kind J) i := by
    obtain ⟨A,bd,sub⟩ := available i ne
    refine choose_bound (J := part kind J i) bd ?_
    intro m hm
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hm
    exact ⟨part_mono kind (legal a ha).1 i,sub a ha,congrFun (legal a ha).2 i⟩
  have inj : Set.InjOn (part kind) F := by
    intro a _ b _ h
    ext x
    have eq := congrArg (fun T => x ∈ T) (congrFun h (kind x))
    simpa [part] using eq
  have sub : F.image (part kind) ⊆ Fintype.piFinset B :=
    image_subset_iff.mpr fun a ha => Fintype.mem_piFinset.mpr fun i => mem_image_of_mem _ ha
  have le := card_le_card sub
  rw [card_image_of_injOn inj,Fintype.card_piFinset,← mul_prod_erase _ _ (mem_univ r)] at le
  have one : (B r).card ≤ 1 := by
    have ss : B r ⊆ {S} := image_subset_iff.mpr fun a ha => mem_singleton.mpr (constant a ha)
    simpa using card_le_card ss
  refine le.trans ?_
  exact (Nat.mul_le_mul one (prod_le_prod' fun i hi => cap i (mem_erase.mp hi).1)).trans
    (by rw [one_mul])

theorem extensions {F : Finset (Finset X)} {N K : Counts} (r : Kind)
    (legal : ∀ m ∈ F, J ⊆ m ∧ counts kind m = K)
    (top : S.card ≤ N r) (sub : ∀ m ∈ F, part kind m r ⊆ S)
    (available : ∀ T ∈ F.image (fun m => part kind m r), ∀ i, i ≠ r →
      ∃ B : Finset X, B.card ≤ N i ∧ ∀ m ∈ F, part kind m r = T → part kind m i ⊆ B) :
    F.card ≤ ∏ i, choices N K (counts kind J) i := by
  let f := fun m => part kind m r
  have first : (F.image f).card ≤ choices N K (counts kind J) r := by
    refine choose_bound (J := part kind J r) top ?_
    intro m hm
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hm
    exact ⟨part_mono kind (legal a ha).1 r,sub a ha,congrFun (legal a ha).2 r⟩
  have link : ∀ m ∈ F, f m ∈ F.image f := fun m hm => mem_image_of_mem _ hm
  have eq := sum_fiberwise_of_maps_to link (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at eq
  let q := ∏ i ∈ univ.erase r, choices N K (counts kind J) i
  rw [← eq,← mul_prod_erase _ _ (mem_univ r)]
  refine le_trans (b := ∑ _ ∈ F.image f, q) (sum_le_sum fun T hT => ?_) ?_
  · refine product_bound kind (J := J) (S := T) r (fun _ hm => (mem_filter.mp hm).2)
      (fun m hm => legal m (mem_filter.mp hm).1) ?_
    intro i ne
    obtain ⟨B,bd,ok⟩ := available T hT i ne
    exact ⟨B,bd,fun m hm => ok m (mem_filter.mp hm).1 (mem_filter.mp hm).2⟩
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ first

#print axioms extensions
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later
