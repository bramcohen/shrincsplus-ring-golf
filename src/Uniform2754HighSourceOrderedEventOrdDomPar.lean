import Uniform2754HighSourceOrderedEventOrdDomWord
import Uniform2754HighSourceOrderedEventOrdSliceStep

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ChildOrder
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000


def par (v : Coord) := 1025*v+1

theorem half : (1025 * 2 : Coord) = 1 := by decide

theorem par_back (v : Coord) : par (v-2) = par v-1 := by
  unfold par
  rw [mul_sub, half]
  abel

theorem par_left (v : Coord) : par (2*v-2) = v := by
  rw [par_back, par, ← mul_assoc, half, one_mul, add_sub_cancel_right]

theorem par_right (v : Coord) : 2*par v-2 = v := by
  rw [par, mul_add, ← mul_assoc, mul_comm (2 : Coord) 1025, half, one_mul, mul_one,
    add_sub_cancel_right]

theorem par_inj : Function.Injective par :=
  Function.LeftInverse.injective (g := fun v => 2*v-2) par_right

theorem kid_iff (S : Finset Site) (x : Site) :
    x ∈ kids S ↔ par (cc x) ∈ S.image cc ∨ par (cc x-2) ∈ S.image cc := by
  rw [mem_kids]
  constructor
  · rintro ⟨y,hy,b,rfl⟩
    rw [cc_step]
    cases b
    · right
      simpa [par_left] using (mem_image_of_mem cc hy : cc y ∈ S.image cc)
    · left
      simpa [par_left] using (mem_image_of_mem cc hy : cc y ∈ S.image cc)
  · rintro (h|h)
    · obtain ⟨y,hy,he⟩ := mem_image.mp h
      refine ⟨y,hy,true,cc_inj ?_⟩
      simp [cc_step, he, par_right]
    · obtain ⟨y,hy,he⟩ := mem_image.mp h
      refine ⟨y,hy,false,cc_inj ?_⟩
      rw [cc_step, he, par_back, mul_sub, mul_one, par_right]
      simp

#print axioms kid_iff
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ChildOrder
