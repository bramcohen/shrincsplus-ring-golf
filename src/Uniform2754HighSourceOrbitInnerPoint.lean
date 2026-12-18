import Uniform2754HighSourceOrbitInner
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.InnerQuota
open Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
variable {H : Type} {p : Tapes H} {f : FrameOf} {q z t : ℕ} {a : H}
def amount (i : ℕ) (x : ℤ) :=
  let d := size (10-i-1)
  (min 768 ((2*x+1)*d) - max 512 ((2*x-1)*d)).toNat

theorem measured {i : ℕ} {x : ℤ} (m : f.marker p t i x a) (hi : i<10) :
    (share f p t a).card = amount i x := by
  let d := size (10-i-1)
  have e : share f p t a =
      Ico (max 512 ((2*x-1)*d)) (min 768 ((2*x+1)*d)) := by
    ext y
    rw [mem_Ico,max_le_iff,lt_min_iff,share,mem_filter,slice,mem_Ico]
    constructor
    · rintro ⟨⟨b,c⟩,j,l,u,n,k⟩
      obtain ⟨rfl,rfl⟩ := FrameOf.oneMark m n (by omega) (by omega)
      exact ⟨⟨b,k.1⟩,c,k.2⟩
    rintro ⟨⟨b,c⟩,g,k⟩
    exact ⟨⟨b,g⟩,i,hi,x,m,c,k⟩
  rw [e,Int.card_Ico]
  rfl

theorem bound {i : ℕ} {x : ℤ} (h : i<10) : amount i x ≤ 2^(10-i) := by
  unfold amount
  dsimp only
  conv_rhs => rw [show 10-i=(10-i-1)+1 by omega,pow_succ]
  change _ ≤ (2:ℕ)^(10-i-1)*2
  have e : ((2*x+1)*size (10-i-1)) - ((2*x-1)*size (10-i-1)) =
      size (10-i-1)*2 := by ring
  have t : size (10-i-1) = ((2:ℕ)^(10-i-1):ℤ) := by simp [size]
  omega

theorem point (h : 0 < credit f p t a) :
    ∃ i ≤ 7,∃ x,f.marker p t i x a ∧
      credit f p t a = amount i x-4 ∧ (x < size i ∨ (i=0 ∧ x=1)) := by
  have pos : 0 < (share f p t a).card := by unfold credit at h;omega
  obtain ⟨y,hy⟩ := card_pos.mp pos
  obtain ⟨hy,i,hi,x,m,c⟩ := mem_filter.mp hy
  have b := bound (x:=x) hi
  have eq : credit f p t a=amount i x-4 := by rw [credit,measured m hi]
  have small : i ≤ 7 := by
    by_contra bad
    have l : 2^(10-i) ≤ (2:ℕ)^2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  refine ⟨i,small,x,m,eq,?_⟩
  by_cases g : x < size i
  · exact Or.inl g
  have e := le_antisymm m.2.1 (le_of_not_gt g)
  subst x
  obtain ⟨_,hi'⟩ := mem_Ico.mp hy
  have l := c.1
  interval_cases i <;> norm_num [size] at l ⊢ <;> omega
#print axioms point
end
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.InnerQuota
