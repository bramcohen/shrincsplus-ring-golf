import Uniform2754HighSourceOrderedEventOrdDenseGeometry

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
namespace Dense
open Finset
noncomputable section
local notation "C" => ZMod 2049
local notation "U" => (8628 / 100000 : ℚ)
set_option maxHeartbeats 1000000

/-- For a pair only the neighbours of the first root kid need protection. -/
def Shape (S rootKid : Finset Site) (As : Finset C) (c1 c2 c3 c4 : C) : Prop :=
  (∃ x : C, x ∈ rootKid.image cc ∧ x+2 ∈ rootKid.image cc ∧
    (¬ Meet S As → x+1 ∉ (kids S ∪ rootKid).image cc ∧ x-1 ∉ (kids S ∪ rootKid).image cc) ∧
    Far x c1 ∧ Far x c2 ∧ Far x c3 ∧ Far x c4) ∨
  ((rootKid.image cc).card ≤ 1 ∧ (¬ Meet S As → ∀ x ∈ rootKid.image cc,
    x+1 ∉ (kids S ∪ rootKid).image cc ∧ x-1 ∉ (kids S ∪ rootKid).image cc))

theorem off {S rootKid : Finset Site} {As : Finset C} {z : C}
    (hr : z ∉ rootKid.image cc) (h0 : 1025*z ∈ As) (h1 : 1025*z+1 ∈ As)
    (hm : ¬ Meet S As) : z ∉ (kids S ∪ rootKid).image cc := by
  rw [image_union, mem_union]
  rintro (hk|hk)
  · obtain ⟨y,hy,ey⟩ := mem_image.mp hk
    obtain ⟨x,hx,b,rfl⟩ := (mem_kids S y).mp hy
    rw [cc_step] at ey
    have e : cc x = 1025*z + (b.toNat : C) := by
      rw [← ey, mul_sub, ← mul_assoc, ← mul_assoc, show (1025:C)*2 = 1 by decide]
      ring
    apply hm
    refine ⟨x,hx,?_⟩
    rw [e]
    cases b
    · simpa using h0
    · simpa using h1
  · exact hr hk

private theorem shape_pair {rootKid S : Finset Site} {As : Finset C} {c1 c2 c3 c4 : C}
    (x : C) (hr : rootKid.image cc ⊆ {x,x+2})
    (hm : ¬ Meet S As → ∀ y ∈ rootKid.image cc,
      y+1 ∉ (kids S ∪ rootKid).image cc ∧ y-1 ∉ (kids S ∪ rootKid).image cc)
    (hf : Far x c1 ∧ Far x c2 ∧ Far x c3 ∧ Far x c4) :
    Shape S rootKid As c1 c2 c3 c4 := by
  by_cases small : (rootKid.image cc).card ≤ 1
  · exact Or.inr ⟨small,hm⟩
  have he : rootKid.image cc = {x,x+2} := eq_of_subset_of_card_le hr (by
    have h := card_insert_le x ({x+2} : Finset C)
    rw [card_singleton] at h
    omega)
  have hx : x ∈ rootKid.image cc := by rw [he]; exact mem_insert_self _ _
  exact Or.inl ⟨x,hx,by rw [he]; simp,fun m => hm m x hx,hf⟩

private theorem far_val (x c : C) (hl : 1019 ≤ (c-x).val) (hu : (c-x).val ≤ 1027) :
    Far x c := ⟨(c-x).val,hl,hu,by rw [ZMod.natCast_zmod_val]; abel⟩

/-- Adapter for the two possible root offsets. The isolation hypothesis
is only needed when the slice misses its parent window. -/
theorem shape_of {rootKid S : Finset Site} {As : Finset C} {c1 c2 c3 c4 : C} (r : C)
    (hs : (∀ z ∈ rootKid, cc z = r+2 ∨ cc z = r+4) ∨
      (∀ z ∈ rootKid, cc z = r+4 ∨ cc z = r+6))
    (h1 : c1 = r+1023) (h2 : c2 = r+1024) (h3 : c3 = r+1025) (h4 : c4 = r+1026)
    (hi : ¬ Meet S As → ∀ v ∈ rootKid, ∀ z ∈ kids S ∪ rootKid,
      cc z ≠ cc v + 1 ∧ cc z ≠ cc v - 1) :
    Shape S rootKid As c1 c2 c3 c4 := by
  have hm : ¬ Meet S As → ∀ x ∈ rootKid.image cc,
      x+1 ∉ (kids S ∪ rootKid).image cc ∧ x-1 ∉ (kids S ∪ rootKid).image cc := by
    intro m x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    constructor
    · intro hz
      obtain ⟨z,hz,e⟩ := mem_image.mp hz
      exact (hi m v hv z hz).1 e
    · intro hz
      obtain ⟨z,hz,e⟩ := mem_image.mp hz
      exact (hi m v hv z hz).2 e
  subst c1 c2 c3 c4
  rcases hs with hs|hs
  · refine shape_pair (r+2) ?_ hm ?_
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      rw [show r+2+2 = r+4 by ring]
      simpa only [mem_insert,mem_singleton] using hs z hz
    exact ⟨⟨1021,by decide,by decide,by push_cast; ring⟩,
      ⟨1022,by decide,by decide,by push_cast; ring⟩,
      ⟨1023,by decide,by decide,by push_cast; ring⟩,
      ⟨1024,by decide,by decide,by push_cast; ring⟩⟩
  · refine shape_pair (r+4) ?_ hm ?_
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      rw [show r+4+2 = r+6 by ring]
      simpa only [mem_insert,mem_singleton] using hs z hz
    exact ⟨⟨1019,by decide,by decide,by push_cast; ring⟩,
      ⟨1020,by decide,by decide,by push_cast; ring⟩,
      ⟨1021,by decide,by decide,by push_cast; ring⟩,
      ⟨1022,by decide,by decide,by push_cast; ring⟩⟩

/-- Current and next windows in chain coordinates. The next window may
come from either parent, or from the original child offset on hill. -/
def credit (p : C) : Finset C := {p+1023,p+1024,p+1025,p+1026}

theorem shape_cc (S rootKid : Finset Site) (p t : C) (hp : p = 2 ∨ p = 3)
    (ht : t = 2 ∨ t = 3 ∨ (t = -2 ∧ p = 2))
    (hr : rootKid.image cc ⊆ {2*p-2,2*p}) :
    Shape S rootKid (credit p) (t+1023) (t+1024) (t+1025) (t+1026) := by
  refine shape_pair (2*p-2) (by simpa only [sub_add_cancel] using hr) ?_ ?_
  · intro hm y hy
    have h := hr hy
    simp only [mem_insert,mem_singleton] at h
    rcases hp with rfl|rfl <;> rcases h with rfl|rfl <;> constructor <;>
      apply off _ _ _ hm
    all_goals first | decide +kernel | intro hz; have hbad := hr hz; revert hbad; decide +kernel
  · rcases hp with rfl|rfl <;> rcases ht with rfl|rfl|⟨rfl,hp'⟩ <;>
      try (exfalso; exact (by decide : (3:C) ≠ 2) hp')
    all_goals
      refine ⟨far_val _ _ ?_ ?_,far_val _ _ ?_ ?_,far_val _ _ ?_ ?_,far_val _ _ ?_ ?_⟩ <;>
      decide +kernel

theorem shape_worst_subset (S rootKid : Finset Site) (hr : rootKid.image cc ⊆ {4,6}) :
    Shape S rootKid {1026,1027,1028,1029} 1025 1026 1027 1028 := by
  exact shape_cc S rootKid 3 2 (Or.inr rfl) (Or.inl rfl) hr

theorem shape_worst (S rootKid : Finset Site) (hr : rootKid.image cc = {4,6}) :
    Shape S rootKid {1026,1027,1028,1029} 1025 1026 1027 1028 :=
  shape_worst_subset S rootKid hr.subset

theorem shape_hill_subset (S rootKid : Finset Site) (hr : rootKid.image cc ⊆ {2,4}) :
    Shape S rootKid {1025,1026,1027,1028} 1021 1022 1023 1024 := by
  have h := shape_cc S rootKid 2 (-2) (Or.inl rfl) (Or.inr (Or.inr ⟨rfl,rfl⟩)) hr
  rw [show (-2:C)+1023 = 1021 by decide, show (-2:C)+1024 = 1022 by decide,
    show (-2:C)+1025 = 1023 by decide, show (-2:C)+1026 = 1024 by decide] at h
  exact h

theorem shape_hill (S rootKid : Finset Site) (hr : rootKid.image cc = {2,4}) :
    Shape S rootKid {1025,1026,1027,1028} 1021 1022 1023 1024 :=
  shape_hill_subset S rootKid hr.subset

#print axioms shape_of
#print axioms shape_cc
end
end Dense
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
