import Alias29CoverPotential
import Alias29CoverBits
namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover
open Contacts _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2200000
set_option maxRecDepth 17000
structure Mark (H : Type) where
  i : ℕ
  x : ℤ
  key : H
variable {H : Type} (f : FrameOf) (p : Tapes H) (t h : ℕ)
def profile : Band (Mark H) where
  left m := L h m.i m.x
  right m := R h m.i m.x
  allowed m := m.i < h ∧ f.marker p t m.i m.x m.key
theorem potential (hh : h ≤ 11) :
    Band.Potential (profile f p t h) (size h) bits Mark.i := by
  refine ⟨by decide,?_⟩
  rintro ⟨i,x,a⟩ ⟨hi,hx,hy,_⟩ r w hl hr hu
  change L h i x ≤ r at hl
  change w ≤ R h i x at hu
  change 0 ≤ x at hx
  change x ≤ size i at hy
  have e : x.toNat ≤ 2^i := by
    have d : (x.toNat:ℤ) ≤ (2:ℤ)^i := by rw [Int.toNat_of_nonneg hx];exact hy
    exact_mod_cast d
  have c := bitsChecked h hh i hi _ e
  rw [Int.toNat_of_nonneg hx] at c
  unfold bcheck at c
  dsimp only at c
  obtain ⟨left,right,steps⟩ := c
  have l := steps (r-L h i x).toNat (by omega)
  have u := steps (w-1-L h i x).toNat (by omega)
  rw [show L h i x + ↑(r-L h i x).toNat=r by omega] at l
  rw [show L h i x + ↑(w-1-L h i x).toNat=w-1 by omega,sub_add_cancel] at u
  refine ⟨l.1,u.2.1,?_⟩
  change i+1 ≤ _
  by_cases d : r < mid h i x
  · exact (left (by omega)).trans (Nat.add_le_add (l.2.2.2.2.1 d) u.2.2.2.1)
  exact (right (by omega)).trans (Nat.add_le_add l.2.2.1 (u.2.2.2.2.2 (by omega)))
theorem physical (blocked : ∀ z, 0 ≤ z → z < size h → f.blocked p t h z) :
    ∃ xs, (profile f p t h).Trail 0 (size h) (-1) 0 xs := by
  apply Band.greedy (start:=0)
  · intro z hz hy
    obtain ⟨i,hi,x,a,m,v⟩ := blocked z hz hy
    refine ⟨⟨i,x,a⟩,⟨hi,m⟩,?_,?_⟩
    · rw [add_zero]; exact max_le hz v.1
    exact lt_min hy v.2
  · exact fun _ _ => min_le_left _ _
  · exact le_rfl
  · have := size_pos h;omega
  intro x _ e
  have hlo : 0 ≤ (profile f p t h).left x := le_max_left _ _
  omega
#print axioms potential
#print axioms physical
end Short2755.Primary.RootGame.Alias29.Reentry.Cover
