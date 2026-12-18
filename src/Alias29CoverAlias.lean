import Alias29CoverComplete
namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover
open Finset Contacts _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2200000
set_option maxRecDepth 17000
variable {H : Type} {f : FrameOf} {p : Tapes H} {t i j : ℕ} {x y : ℤ} {a : H}
theorem reuse (u : f.marker p t i x a) (v : f.marker p t j y a) (l : i < j) (h : j≤10) :
    j=10 ∧ (x=0 ∨ x=size i) := by
  have e : j=10 := by
    by_contra s
    exact FrameOf.noLater u v l (by omega)
  refine ⟨e,?_⟩
  obtain ⟨d,rfl⟩ : ∃ d, j=i+(d+1) := ⟨j-i-1,by omega⟩
  obtain ⟨z,w,_,_,lo,hi⟩ := enclosure (FrameOf.advanceSite u.2.2 (d+1)) u.1 u.2.1
    (size_pos i) (splitSize i d)
  rw [e] at hi
  change x < size i → z < 1024 at hi
  by_contra bad
  have ux := u.1
  have vx := u.2.1
  have b := lo (by omega)
  have c := hi (by omega)
  have o := v.2.1
  rw [e] at o
  change y≤1024 at o
  exact altExclusion (a:=0) (b:=1024) w (by omega) (by omega) ⟨y,v.1,o,v.2.2.symm⟩
theorem sameTime (u : f.marker p t i x a) (v : f.marker p t i y a) (h : i≤10) : x=y := by
  have e := size_mono h
  change size i ≤ 1024 at e
  unfold FrameOf.marker FrameOf.atSite Geometry.same at u v
  omega
def role (m : Mark H) : H ⊕ Bool :=
  if m.i≤9 ∧ m.x=0 then .inr false else
  if m.i≤9 ∧ m.x=size m.i then .inr true else .inl m.key
theorem roleUnique {I : Type} (m : I → Mark H)
    (v : ∀ i, (profile f p t 11).allowed (m i))
    (l : Function.Injective (fun i => (profile f p t 11).left (m i)))
    (r : Function.Injective (fun i => (profile f p t 11).right (m i))) :
    Function.Injective (fun i => role (m i)) := by
  intro b c e
  obtain ⟨ub,u⟩ := v b
  obtain ⟨vc,w⟩ := v c
  change (m b).i < 11 at ub
  change (m c).i < 11 at vc
  simp only [role] at e
  split_ifs at e <;> simp at e
  · apply l
    change L _ _ _ = L _ _ _
    have h (m : Mark H) (hx : m.x=0) : L 11 m.i m.x=0 := by
      unfold L;rw [hx, mul_zero,zero_sub,neg_one_mul];have := size_pos (11-m.i-1);omega
    rw [h _ (by tauto),h _ (by tauto)]
  · apply r
    have h (m : Mark H) (hx : m.x=size m.i) (he : m.i < 11) : R 11 m.i m.x=size 11 := by
      unfold R;rw [hx,add_mul,one_mul,←FrameOf.depthProduct he];have := size_pos (11-m.i-1);omega
    exact (h (m b) (by tauto) ub).trans (h (m c) (by tauto) vc).symm
  · have eq := e
    rw [eq] at u
    rcases lt_trichotomy (m b).i (m c).i with d|d|d
    · have := reuse u w d (by omega);omega
    · rw [d] at u
      have hx := sameTime u w (by omega)
      apply r
      simp only [profile,d,hx]
    have := reuse w u d (by omega);omega
#print axioms roleUnique
end Short2755.Primary.RootGame.Alias29.Reentry.Cover
