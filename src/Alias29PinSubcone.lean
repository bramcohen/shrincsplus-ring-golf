import Alias29PinHalf
namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover
open Contacts _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000
variable {H : Type} {p : Tapes H} {f : FrameOf} {t h : ℕ}
def inner (p : Tapes H) (f : FrameOf) (t h : ℕ) : Band (Mark H) where
  left m := L h (m.i-1) m.x
  right m := R h (m.i-1) m.x
  allowed m := 0 < m.i ∧ m.i ≤ h ∧ f.marker p t m.i m.x m.key
theorem subcone {l r : ℤ} {xs : List (Mark H)}
    (e : ((profile f p t (h+1)).clip (size h)).Trail 0 (size h) l r xs)
    (ne : ∀ m ∈ xs, m.i ≠ 0) :
    (inner p f t h).Trail 0 (size h) l r xs := by
  induction e with
  | done => exact .done
  | @take l r m xs a b c ih =>
    have j := ne m List.mem_cons_self
    have eq : h+1-m.i-1=h-(m.i-1)-1 := by omega
    let D := (profile f p t (h+1)).clip (size h)
    have el : D.left m=(inner p f t h).left m := by simp [D,Band.clip,inner,profile,L,eq]
    have er : D.right m=(inner p f t h).right m := by
      simp only [D,Band.clip,inner,profile,R,eq,←min_assoc,min_eq_left (size_mono (show h ≤ h+1 by omega))]
    have d := ih (fun z hz => ne z (List.mem_cons_of_mem _ hz))
    change (inner p f t h).Trail 0 (size h) (r+0) (D.right m) xs at d
    rw [er] at d
    exact .take ⟨⟨Nat.pos_of_ne_zero j,Nat.le_of_lt_succ a.1.1,a.1.2⟩,by rw [←el];exact a.2.1,by rw [←er];exact a.2.2⟩ (by rw [←el];exact b) d
theorem halfOrigin {xs : List (Mark H)} (e : half f p t h xs)
    {m : Mark H} (u : m ∈ xs) (z : m.i=0) : xs.length=1 ∧ m.x=0 := by
  obtain ⟨_,q,v⟩ := halfSmall e u
  have b := q.1
  rw [z] at v
  change m.x ≤ 1/2 at v
  have s : m.x=0 := by omega
  let D := (profile f p t (h+1)).clip (size h)
  have l : D.left m=0 := by
    simp [D,Band.clip,profile,L,z,s];have := size_pos h;omega
  have r : D.right m=size h := by
    simp [D,Band.clip,profile,R,z,s];exact size_mono (by omega)
  have single {l' r' : ℤ} {ys : List (Mark H)} (k : D.Trail 0 (size h) l' r' ys)
      (start : r'=0) (v : m ∈ ys) : ys.length=1 := by
    cases k with
    | done => simp at v
    | @take _ _ x zs a d k =>
      rcases List.mem_cons.mp v with rfl|v
      · have hnil : zs=[] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro y hy
          have h1 := (Band.Trail.after D k y hy).2.2
          have h2 : D.right y ≤ size h := min_le_left _ _
          omega
        rw [hnil];rfl
      have h1 := (Band.Trail.after D k _ v).2.1
      omega
  exact ⟨single e rfl u,s⟩
#print axioms subcone
#print axioms halfOrigin
end Short2755.Primary.RootGame.Alias29.Reentry.Cover
