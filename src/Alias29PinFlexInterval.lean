import Alias29PinFlexClub
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}

variable {j i t u : ℕ} {M : ℚ} {U V : Finset X} {f : FrameOf}
def origin (f : FrameOf) (j u : ℕ) (lo : ℤ) :=
  ((size j*f.site.val+(if f.reverse then size j-1-(lo+u-1)-1024 else 1024+lo))%2049).toNat
theorem indexOf {x lo : ℤ} {y : Site} (e : f.atSite j y (1024+x)) (l : lo ≤ x)
    (h : x < lo+u) : ∃ k : Fin u,y.val = (origin f j u lo+k.val)%2049 := by
  let z := if f.reverse then lo+u-1-x else x-lo
  have v : 0 ≤ z ∧ z < u := by unfold z;split <;> omega
  refine ⟨⟨z.toNat,by omega⟩,?_⟩
  change y.val = (origin f j u lo+z.toNat)%2049
  have := y.isLt
  cases c : f.reverse <;>
    simp only [z,origin,FrameOf.atSite,Geometry.same,orient,c,Bool.false_eq_true,↓reduceIte] at e ⊢ <;> omega
theorem Club.interval (h : Club p w U i j M) (sub : V ⊆ U) (lo : ℤ) (pos : 0<u)
    (span : ∀ a ∈ V,∃ x,markAt (p a) w i j x ∧ lo ≤ x ∧ x < lo+u)
    (l : i+1+j ≤ t) (b : t ≤ 44) {y : Site} (dest : ∀ a ∈ V,(p a).site t=y) :
    Sparse p blank V t (M*(ceiling (u*2^(t-(i+1+j))):ℚ)/2^(t-(i+1+j))) := by
  letI : Nonempty (Fin u) := ⟨⟨0,pos⟩⟩
  have each (a) (v : a ∈ V) : ∃ k : Fin u,
      ((p a).site (i+1+j)).val=(origin (frame w i) j u lo+k.val)%2049 := by
    obtain ⟨x,m,r,s⟩ := span a v
    exact indexOf (y:=(p a).site (i+1+j)) m.2.2 r s
  choose! k hk using each
  have old : Sparse p k V (i+1+j) M := by
    apply perSite
    intro T st eq
    apply h.one T (st.trans sub)
    intro a ha b hb
    exact Fin.ext (by rw [hk a (st ha),hk b (st hb),eq a ha b hb])
  exact cluster old (Subset.refl _) l b _ hk dest
#print axioms Club.interval

end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
