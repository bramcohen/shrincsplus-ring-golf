import Alias29CoverSteps
import Alias29CoverClip
namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover
open Contacts _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {H : Type} {p : Tapes H} {f : FrameOf} {t h : ℕ}
def half (f : FrameOf) (p : Tapes H) (t h : ℕ) :=
  ((profile f p t (h+1)).clip (size h)).Trail 0 (size h) (-1) 0
theorem halfExists (j : Joined p (h+1) t f.site) (v : ¬Visited p t f.site) :
    ∃ xs, half f p t h xs := by
  apply Band.greedy (start:=0)
  · intro z hz hy
    have g := hy.trans_le (size_mono (show h ≤ h+1 by omega))
    obtain ⟨i,hi,x,a,m,w⟩ := FrameOf.completeCover f p t j v z hz g
    refine ⟨⟨i,x,a⟩,⟨hi,m⟩,?_,?_⟩
    · rw [add_zero];exact max_le hz w.1
    exact lt_min hy (lt_min g w.2)
  · exact fun _ _ => min_le_left _ _
  · exact le_rfl
  · have := size_pos h;omega
  intro x _ e
  have hlo : 0 ≤ (profile f p t (h+1)).left x := le_max_left _ _
  change (profile f p t (h+1)).left x ≤ -1 at e
  omega
theorem halfSmall {xs : List (Mark H)} (e : half f p t h xs) {m : Mark H} (u : m ∈ xs) :
    m.i ≤ h ∧ f.marker p t m.i m.x m.key ∧ m.x ≤ size m.i/2 := by
  let D := (profile f p t (h+1)).clip (size h)
  have v (l r : ℤ) (ys : List (Mark H)) (k : D.Trail 0 (size h) l r ys) (w : m ∈ ys) :
      D.left m < size h := by
    induction k with
    | done => simp at w
    | @take l r y zs a b c ih =>
      rcases List.mem_cons.mp w with rfl|s
      · exact (show D.left m ≤ r by simpa using a.2.1).trans_lt
          (a.2.2.trans_le (min_le_left ..))
      exact ih s
  obtain ⟨l,z⟩ := (Band.Trail.after _ e m u).1
  refine ⟨Nat.le_of_lt_succ l,z,?_⟩
  have d := (max_lt_iff.mp (show L (h+1) m.i m.x < size h from v _ _ _ e u)).2
  by_contra n
  have k := Int.mul_le_mul_of_nonneg_right (show size m.i ≤ 2*m.x-1 by omega)
    (show 0 ≤ size (h+1-m.i-1) by have := size_pos (h+1-m.i-1);omega)
  have q := FrameOf.depthProduct l
  rw [size_succ,Int.mul_assoc] at q
  omega
#print axioms halfSmall
#print axioms halfExists
end Short2755.Primary.RootGame.Alias29.Reentry.Cover
