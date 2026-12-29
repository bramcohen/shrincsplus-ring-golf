import Uniform2752InteriorBandMinRef
import Uniform2752InteriorBandEndsFee
import Uniform2752InteriorBandSieveBinsRef

/-! Identify the gap key, endpoint fee and profile support of
a physical minimal set in the bins reference. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset Direct Profile
open Uniform2752InteriorBandSieveRef (minimal)
open Uniform2752InteriorBandSieveBinsRef
open scoped Classical
noncomputable section
set_option autoImplicit false

def Box (v : Profile.Key) := v.g < 129 ∧ v.a < 7 ∧ v.z < 7 ∧ v.e < 3

variable {S : Finset Arc}

theorem box (h : Valid S) : Box (profile S) := by
  have g : (missing S).card < 129 := by
    have le : (missing S).card ≤ (range 128).card := card_le_card sdiff_subset
    rw [card_range] at le
    exact Nat.lt_succ_of_le le
  refine ⟨g,?_,tag_bound h.1 h.2.1,(early S).isLt⟩
  change tag far S < 7
  by_cases has : ∃ x ∈ S, far x
  · obtain ⟨x,hx,a⟩ := has
    rw [present h.1 h.2.1 (Or.inl rfl) hx a]
    omega
  rw [(zero _ _).mpr has]
  decide

theorem premium (h : Valid S) :
    Family.premium S = (fee (profile S).a (profile S).z : ℚ) / 91 := by
  rw [charged h.1 h.2.1]
  simp only [profile,Profile.left,Profile.right,fee,FAR,NEAR,Nat.cast_mul]
  ring

theorem supported (h : Valid S) :
    let v := profile S
    minimal v.m v.g v.a v.z v.e ≠ 0 := by
  have le := physical_count {S} (by simpa using h) (profile S)
  have pos : 0 < minimal (profile S).m (profile S).g (profile S).a (profile S).z (profile S).e :=
    lt_of_lt_of_le (card_pos.mpr ⟨S,by simp⟩) le
  exact pos.ne'

theorem gap_mem (h : Valid S) (skip : ¬(S.card = 3 ∧ (missing S).card = 0)) :
    (missing S).card ∈ gapList S.card (eta (tag far S) (tag near S)) := by
  obtain ⟨g,a,z,e⟩ := box h
  refine List.mem_filter.mpr ⟨List.mem_range.mpr g,?_⟩
  rw [gapHas,Bool.and_eq_true]
  refine ⟨by simp; simp at skip; tauto, List.any_eq_true.mpr ⟨_,List.mem_range.mpr a,
    List.any_eq_true.mpr ⟨_,List.mem_range.mpr z,List.any_eq_true.mpr
    ⟨_,List.mem_range.mpr e,?_⟩⟩⟩⟩
  rw [Bool.and_eq_true]
  exact ⟨by simp [profile],bne_iff_ne.mpr (supported h)⟩

#print axioms gap_mem
#print axioms premium
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
