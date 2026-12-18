import Alias29CoverAlias
/-! Reach: the level-10 mark of a returning key lands within 2^(9-i) of an end, where i is the
level of the key's head end tile. With the review's alias weight v(y) = 1024 >> (1 + bitlen d),
d = min(y, 1024-y), this gives returnPin's 2^-(10-i) ≤ v(y)/1024 for every return. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover
open Finset Contacts _root_.Short2755.Primary.RootGame.Alias29.Geometry
variable {H : Type} {f : FrameOf} {p : Tapes H} {t i j : ℕ} {x y : ℤ} {a : H}

theorem reach (u : f.marker p t i x a) (v : f.marker p t j y a) (l : i < j) (h : j = 10) :
    (x = 0 → 1024 - y < size (9-i)) ∧ (x = size i → y < size (9-i)) := by
  obtain ⟨d,rfl⟩ : ∃ d, j=i+(d+1) := ⟨j-i-1,by omega⟩
  obtain ⟨z,lo,hi,s⟩ := lift (FrameOf.advanceSite u.2.2 (d+1))
  have sp : size (i+(d+1)) = 2*size d*size i := splitSize i d
  have s10 : size (i+(d+1)) = 1024 := by rw [h]; rfl
  have sd : size d ≤ 512 := by
    have := size_mono (show d ≤ 9 by omega)
    exact this
  have w := v.2.2
  have y0 := v.1
  have y1 := v.2.1
  change y ≤ size (i+(d+1)) at y1
  rw [s10] at y1
  rw [show 9-i = d by omega]
  unfold FrameOf.atSite Geometry.same at w
  unfold Geometry.same at s
  constructor
  · intro hx
    subst hx
    simp only [mul_zero, zero_sub, zero_add] at lo hi
    omega
  · intro hx
    rw [hx, ←sp, s10] at lo hi
    omega
#print axioms reach
end Short2755.Primary.RootGame.Alias29.Reentry.Cover
