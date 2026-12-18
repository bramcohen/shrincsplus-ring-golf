import Uniform2754OrdinaryShift
import Uniform2754OrdinaryDelay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Second
open Contacts PhysicalRanks Finset Partial Partial.Flex Partial.Flex.Wide.History2754
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {H : Type} [Fintype H] [DecidableEq H] {a : H → Path} {w : Path}
    {q z : ℕ} {d : Fin 4}

omit [Fintype H] [DecidableEq H] in
theorem recover {i j : ℕ} {x : ℤ} {b : H} {c : H → Column} {y : Column}
    (hi : i < 36) (hj : j ≤ 8)
    (m : (frame (completePath w y) i).marker (paths (fun k => completePath (a k) (c k)))
        (i+1) j x b) : markAt (a b) w i j x := by
  rw [extFrame w y (by omega : i < 44)] at m
  refine ⟨m.1,m.2.1,?_⟩
  have e := m.2.2
  change (frame w i).atSite j ((completePath (a b) (c b)).site (i+1+j)) (1024+x) at e
  rw [unchangedSite _ _ (by omega : i+1+j ≤ 44)] at e
  exact e

def roster (a : H → Path) (w : Path) (i q z : ℕ) : Prop :=
  (∃ s : H → ℕ, need q z (i+1) 512 ≤ ∑ b, s b ∧
    ∀ b, 0 < s b → ∃ j, 1 ≤ j ∧ j ≤ 8 ∧ ∃ x, markAt (a b) w i j x ∧
      x < size j ∧ s b = Wave.amount 512 10 j x - 2) ∨
  (∃ r, markAt (a r) w i 0 0 ∧ ∃ s : H → ℕ,
    256-Wave.window q z (36-(i+1)) 256-q*2 ≤ ∑ b, s b ∧
    ∀ b, 0 < s b → b ≠ r ∧ ∃ j, 1 ≤ j ∧ j ≤ 8 ∧ ∃ x, markAt (a b) w i j x ∧
      0 < x ∧ x < size j ∧ s b = fee j x - 2)

theorem obtainRoster (hq : Fintype.card H ≤ q) (v : Wave.valid q z)
    (e : possible a w d) : roster a w (28+d.val) q z := by
  obtain ⟨R,c,y,e⟩ := e
  let i := 28+d.val
  let p := paths (fun b => completePath (a b) (c b))
  let f := frame (completePath w y) i
  have lo : 29 ≤ i+1 := by unfold i; omega
  have hi : i < 36 := by unfold i; omega
  have j : Joined p (46-(i+1)) (i+1) f.site := by
    rw [show 46-(i+1)=45-i by omega]
    exact e.1
  by_cases h : ∃ r, f.marker p (i+1) 0 0 r
  · obtain ⟨r,m⟩ := h
    refine Or.inr ⟨r,recover hi (by decide) m,fun b => (strip f p (i+1) b).card-2,
      stripQuota j e.2.1 lo hi hq v,?_⟩
    intro b hb
    obtain ⟨k,l,u,x,n,bx,ux,eq⟩ := noDuplicate ⟨r,m⟩ e.2.2.1 hb
    refine ⟨?_,k,l,u,x,recover hi u n,bx,ux,congrArg (fun t : ℕ => t-2) eq⟩
    rintro rfl
    obtain ⟨eq',_⟩ := FrameOf.oneMark m n (by decide) (by omega)
    omega
  refine Or.inl ⟨pts f p (i+1) 512,?_,?_⟩
  · exact Wave.excess j e.2.1 (by omega) (by omega) (by decide) (by decide) hq v 2
  intro b hb
  obtain ⟨k,u,x,m,bx,eq⟩ := (small h hb).2
  refine ⟨k,?_,u,x,recover hi u m,bx,eq⟩
  by_contra! hk
  have z' : k=0 := by omega
  subst k
  change x < 1 at bx
  have hx : x=0 := by have := m.1;omega
  subst x
  exact h ⟨b,m⟩
#print axioms obtainRoster
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Second
