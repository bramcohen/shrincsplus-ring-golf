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

theorem shape_worst (S rootKid : Finset Site) (hr : rootKid.image cc = {4,6}) :
    Shape S rootKid {1025,1026,1027,1028} 1025 1026 1027 1028 := by
  left
  refine ⟨4, by rw [hr]; decide, by rw [hr]; decide, ?_, ?_⟩
  · intro hm
    exact ⟨off (by rw [hr]; decide) (by decide) (by decide) hm,
      off (by rw [hr]; decide) (by decide) (by decide) hm⟩
  · exact ⟨⟨1021,by decide,by decide,by decide⟩, ⟨1022,by decide,by decide,by decide⟩,
      ⟨1023,by decide,by decide,by decide⟩, ⟨1024,by decide,by decide,by decide⟩⟩

theorem shape_hill (S rootKid : Finset Site) (hr : rootKid.image cc = {2,4}) :
    Shape S rootKid {1025,1026,1027,1028} 1021 1022 1023 1024 := by
  left
  refine ⟨2, by rw [hr]; decide, by rw [hr]; decide, ?_, ?_⟩
  · intro hm
    exact ⟨off (by rw [hr]; decide) (by decide) (by decide) hm,
      off (by rw [hr]; decide) (by decide) (by decide) hm⟩
  · exact ⟨⟨1019,by decide,by decide,by decide⟩, ⟨1020,by decide,by decide,by decide⟩,
      ⟨1021,by decide,by decide,by decide⟩, ⟨1022,by decide,by decide,by decide⟩⟩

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
  by_cases small : (rootKid.image cc).card ≤ 1
  · exact Or.inr ⟨small,hm⟩
  left
  have pair : ∀ x : C, (∀ z ∈ rootKid, cc z = x ∨ cc z = x+2) →
      x ∈ rootKid.image cc ∧ x+2 ∈ rootKid.image cc := by
    intro x hp
    constructor
    · by_contra hn
      have hsub : rootKid.image cc ⊆ {x+2} := by
        intro y hy
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
        exact mem_singleton.mpr ((hp z hz).resolve_left
          (fun e => hn (mem_image.mpr ⟨z,hz,e⟩)))
      exact small ((card_le_card hsub).trans (by simp))
    · by_contra hn
      have hsub : rootKid.image cc ⊆ {x} := by
        intro y hy
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
        exact mem_singleton.mpr ((hp z hz).resolve_right
          (fun e => hn (mem_image.mpr ⟨z,hz,e⟩)))
      exact small ((card_le_card hsub).trans (by simp))
  subst c1 c2 c3 c4
  rcases hs with hs|hs
  · obtain ⟨hx,hy⟩ := pair (r+2) (by
      rw [show r+2+2 = r+4 by ring]
      exact hs)
    exact ⟨r+2,hx,hy,fun m => hm m _ hx,
      ⟨1021,by decide,by decide,by push_cast; ring⟩,
      ⟨1022,by decide,by decide,by push_cast; ring⟩,
      ⟨1023,by decide,by decide,by push_cast; ring⟩,
      ⟨1024,by decide,by decide,by push_cast; ring⟩⟩
  · obtain ⟨hx,hy⟩ := pair (r+4) (by
      rw [show r+4+2 = r+6 by ring]
      exact hs)
    exact ⟨r+4,hx,hy,fun m => hm m _ hx,
      ⟨1019,by decide,by decide,by push_cast; ring⟩,
      ⟨1020,by decide,by decide,by push_cast; ring⟩,
      ⟨1021,by decide,by decide,by push_cast; ring⟩,
      ⟨1022,by decide,by decide,by push_cast; ring⟩⟩

#print axioms shape_of

end
end Dense
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
