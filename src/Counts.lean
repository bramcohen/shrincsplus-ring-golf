import Contacts
namespace Return2049
open Finset
instance (m s : ℕ) : Decidable (touch m s) := by unfold touch; infer_instance
instance (m : ℕ) : Decidable (active m) := by unfold active; infer_instance

def small (lo : ℕ) := (range 144).filter fun i =>
  let w := 2049*(i/16)+i%16
  lo+4 ≤ w ∧ w < 16396 ∧ active (w-4)
def unpack (i : ℕ) := 2049*(i/16)+i%16-4
def pool (lo : ℕ) := (Ico lo 16392).filter active

theorem bij (lo : ℕ) : (pool lo).card = (small lo).card := by
  have e : (small lo).image unpack = pool lo := by
    ext m
    simp only [mem_image,small,mem_filter,mem_range,pool,mem_Ico,unpack]
    constructor
    · rintro ⟨i,⟨_,h,g,a⟩,rfl⟩
      exact ⟨⟨by omega,by omega⟩,a⟩
    · rintro ⟨⟨h,g⟩,a⟩
      obtain ⟨k,hk,gk⟩ := radius m a
      let i := 16*k+(m+4-2049*k)
      have e : 2049*(i/16)+i%16=m+4 := by unfold i; omega
      refine ⟨i,⟨by unfold i; omega,?_,?_,?_⟩,?_⟩
      · omega
      · omega
      · simpa only [e,Nat.add_sub_cancel] using a
      · omega
  rw [←e,card_image_of_injOn]
  intro i hi j hj h
  have hi₁ : lo+4 ≤ 2049*(i/16)+i%16 := (mem_filter.mp hi).2.1
  have hj₁ : lo+4 ≤ 2049*(j/16)+j%16 := (mem_filter.mp hj).2.1
  unfold unpack at h
  omega

theorem firstCount : (pool 0).card = 88 := by
  rw [bij]
  decide +kernel
theorem laterCount : (pool 8).card = 80 := by
  rw [bij]
  decide +kernel
#print axioms firstCount
#print axioms laterCount
end Return2049
