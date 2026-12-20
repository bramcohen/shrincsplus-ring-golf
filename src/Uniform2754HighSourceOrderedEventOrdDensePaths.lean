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

end
end Dense
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
