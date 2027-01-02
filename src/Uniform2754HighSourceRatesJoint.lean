import Uniform2754HighSourceCheckpointLaw
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 4000000
section
inductive Shape where
  | left | right | full
  deriving DecidableEq

def Shape.a : Shape → ℕ
  | .left => 0 | _ => 1

def Shape.b : Shape → ℕ
  | .right => 0 | _ => 1

abbrev Weights := ℕ × ℕ × ℕ

def late (s : Shape) : Weights := (1,1,1+s.b)

def window (s : Shape) (d : ℕ) : List Weights :=
  if d≥13 then [(1,1,1)]
  else if d=12 then [late s]
  else
  match s with
  | .full =>
    if d=11 then [(0,2,0),(1,1,2),(2,0,4)]
    else [(0,4,0),(1,1,2),(2,0,4),(0,0,8),(if d=10 then 4 else 8,0,0)]
  | .right =>
    if d=11 then [(2,0,2),(0,2,2),(1,1,1)]
    else [(2,0,2),(0,4,4),(1,1,1),(if d=10 then 4 else 8,0,0)]
  | .left =>
    if d=11 then [(1,0,4),(1,2,0),(1,1,2)]
    else [(1,0,4),(1,1,2),(2,4,0),(0,0,8)] ++ if d=10 then [] else [(4,0,0)]

def covered (s : Shape) (d : ℕ) (w : Weights) :=
  ∃ v ∈ window s d, w ≤ v

def possible (p start : ℤ) (bits : ℕ) (m : ℕ) :=
  m ≤ 2^(11-bits) ∧ (m ≠ 0 → ∃ z : ℤ, 0 ≤ z ∧ z < size bits ∧
    Geometry.same p (start*size bits + z))

def present (s : Shape) (d : ℕ) (p : ℤ) (w : Weights) :=
  possible p 1024 (d-s.a) w.1 ∧
  possible p 1025 (d-1) w.2.1 ∧
  (possible p (2*(1024+size s.b)) (d-s.b-1) w.2.2 ∨
   possible p (2*(1024+size s.b)+1) (d-s.b-1) w.2.2)

theorem conflict {p a b : ℤ} {j k x y : ℕ}
    (u : possible p a j x) (v : possible p b k y)
    (gap : size j ≤ (b*size k-a*size j)%2049)
    (hi : (b*size k-a*size j)%2049 ≤ 2049-size k) :
    x=0 ∨ y=0 := by
  by_cases e : x=0
  · exact .inl e
  right
  by_contra f
  obtain ⟨z,hz,lz,mz⟩ := u.2 e
  obtain ⟨w,hw,lw,mw⟩ := v.2 f
  unfold Geometry.same at *
  omega

theorem pointMenus (s : Shape) (d : ℕ) (h : 10 ≤ d) (l : d ≤ 11) (p : ℤ) (w : Weights)
    (a : present s d p w) : covered s d w := by
  rcases w with ⟨x,y,z⟩
  obtain ⟨u,v,r⟩ := a
  have hx := u.1
  have hy := v.1
  have hz := r.elim (fun h => h.1) (fun h => h.1)
  cases s <;> interval_cases d
  all_goals
    simp [Shape.a,Shape.b] at u v r hx hy hz
    simp [covered,window,Prod.le_def]
    rcases r with r|r
    all_goals
      try have uv := conflict u v (by decide) (by decide)
      try have ur := conflict u r (by decide) (by decide)
      try have vr := conflict v r (by decide) (by decide)
      omega
#print axioms pointMenus
end

instance (s : Shape) (d : ℕ) (w : Weights) : Decidable (covered s d w) := by
  unfold covered
  infer_instance

theorem move (s : Shape) (d : ℕ) (v : Weights) (h : v ∈ window s (d+1)) :
    covered s d v := by
  by_cases a : d<9
  · exact ⟨v,by rw [show window s d=window s (d+1) by cases s <;> interval_cases d <;> rfl]; exact h,le_rfl⟩
  by_cases b : 13≤d
  · exact ⟨v,by simpa only [window,if_pos b,if_pos (by omega : 13≤d+1)] using h,le_rfl⟩
  have e : ∀ w ∈ window s (d+1), covered s d w := by
    cases s <;> interval_cases d <;> decide
  exact e _ h

theorem earlier {s : Shape} {d j : ℕ} {w : Weights} (h : j≤d) (e : covered s d w) :
    covered s j w := by
  induction h with
  | refl => exact e
  | @step k _ ih =>
    obtain ⟨v,m,l⟩ := e
    obtain ⟨z,g,q⟩ := move s k v m
    exact ih ⟨z,g,l.trans q⟩

def allowed (s : Shape) (d : ℕ) (p : ℤ) (w : Weights) :=
  if d<9 then w=(0,0,0)
  else if d=9 then w ≤ (2^(2+s.a),0,0)
  else if d≤11 then present s d p w
  else if d=12 then w ≤ late s else w ≤ (1,1,1)

theorem envelope {s : Shape} {d j : ℕ} {p : ℤ} {w : Weights}
    (h : j≤d) (e : allowed s d p w) : covered s j w := by
  unfold allowed at e
  split at e
  next t =>
    subst w
    exact earlier (by omega : j≤9) (by cases s <;> decide)
  apply earlier h
  split at e
  next t =>
    subst d
    obtain ⟨v,m,l⟩ : covered s 9 (2^(2+s.a),0,0) := by cases s <;> decide
    exact ⟨_,m,e.trans l⟩
  split at e
  next t => exact pointMenus s d (by omega) t p w e
  split at e
  next t =>
    subst d
    exact ⟨late s,by simp [window],e⟩
  exact ⟨(1,1,1),by simp [window,show d≥13 by omega],e⟩
#print axioms envelope
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
