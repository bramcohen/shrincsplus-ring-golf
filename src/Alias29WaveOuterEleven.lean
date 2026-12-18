import Alias29WaveWitness
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave
open Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 15000
variable {H : Type} {p : Tapes H} {f : FrameOf} {q z t J i j : ℕ} {a : H} {x y : ℤ}
theorem clipped (l : i<11) (e : FrameOf.covers i x 11 y) (h : y<1024) :
    x ≤ size i / 2 := by
  have r := e.1
  by_contra bad
  have d := Int.mul_le_mul_of_nonneg_right (show size i ≤ 2*x-1 by omega)
    (show 0 ≤ size (11-i-1) by have := size_pos (11-i-1);omega)
  have w := FrameOf.depthProduct l
  rw [Int.mul_assoc] at w
  change 2048 = _ at w
  omega
theorem noSecond (u : f.marker p t i x a) (v : f.marker p t j y a)
    (e : x ≤ size i/2) (b : y ≤ size j/2) (l : i<j) (h : j<11) : False := by
  obtain ⟨d,rfl⟩ : ∃ d, j = i+(d+1) := ⟨j-i-1,by omega⟩
  exact outerUnique (FrameOf.advanceSite u.2.2 (d+1)) u.1 (by omega : 2*x ≤ size i)
    (by omega) ⟨y,v.1,b,v.2.2.symm⟩
theorem uniqueHalf (u : f.marker p t i x a) (v : f.marker p t j y a)
    (e : x ≤ size i/2) (b : y ≤ size j/2) (l : i<11) (h : j<11) : i=j ∧ x=y := by
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (noSecond u v e b lt h).elim
  · subst j
    have d := size_mono (show i ≤ 10 by omega)
    change size i ≤ 1024 at d
    have c := u.2.2
    have r := v.2.2
    have := u.1
    have := v.1
    unfold FrameOf.atSite Geometry.same at c r
    exact ⟨rfl,by omega⟩
  exact (noSecond v u b e gt l).elim
theorem amountEleven (m : f.marker p t i x a) (hi : i<11) (e : x ≤ size i/2) :
    (allot f p t 11 1024 a).card = amount 1024 11 i x := by
  let d := size (11-i-1)
  have h : allot f p t 11 1024 a =
      Ico (max 0 ((2*x-1)*d)) (min 1024 ((2*x+1)*d)) := by
    ext y
    rw [mem_Ico,max_le_iff,lt_min_iff,allot,mem_filter,mem_Ico]
    constructor
    · rintro ⟨⟨b,c⟩,j,l,u,n,k⟩
      obtain ⟨rfl,rfl⟩ := uniqueHalf m n e (clipped l k c) hi l
      exact ⟨⟨b,k.1⟩,c,k.2⟩
    rintro ⟨⟨b,c⟩,g,k⟩
    exact ⟨⟨b,g⟩,i,hi,x,m,c,k⟩
  rw [h,Int.card_Ico]
  rfl
#print axioms amountEleven
end
end Short2755.Primary.RootGame.Alias29.Contacts.Wave
