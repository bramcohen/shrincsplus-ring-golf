import Alias29PinHalf
namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover
open Contacts _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
section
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
end

variable {H : Type} {f : FrameOf} {p : Tapes H} {t h : ℕ} {l r : ℤ} {xs : List (Mark H)}
def down (z : Mark H) : Tile := (z.i-1,z.x)
theorem subRoutes (e : (inner p f t h).Trail 0 (size h) l r xs) :
    xs.map down ∈ routes h h xs.length l r := by
  induction e with
  | done => simp [routes]
  | @take l r m xs u v t ih =>
    have a : L h (m.i-1) m.x ≤ r := by simpa [inner] using u.2.1
    have c : r < R h (m.i-1) m.x := u.2.2
    have z := tileForced a c
    have q : legal h l r (m.i-1) := by unfold legal;rw [←z];exact ⟨v,a,c⟩
    rw [List.length_cons,routes,List.mem_flatMap]
    have e := u.1.1
    have d := u.1.2.1
    refine ⟨m.i-1,List.mem_range.mpr (by omega),?_⟩
    rw [if_pos q,←z]
    simp only [add_zero] at ih
    exact List.mem_map.mpr ⟨_,ih,rfl⟩
def up (z : Tile) : Tile := (z.1+1,z.2)
def lastRoutes (h m : ℕ) :=
  (if m=1 then [[(0,0)]] else []) ++ (routes h h m (-1) 0).map (List.map up)
theorem lastList (e : half f p t h xs) : xs.map forget ∈ lastRoutes h xs.length := by
  rw [lastRoutes,List.mem_append]
  by_cases ne : ∀ m ∈ xs, m.i ≠ 0
  · right
    refine List.mem_map.mpr ⟨_,subRoutes (subcone e ne),?_⟩
    rw [List.map_map]
    apply List.map_congr_left
    intro m hm
    have l := ne m hm
    exact Prod.ext (show m.i-1+1=m.i by omega) rfl
  push Not at ne
  obtain ⟨m,u,z⟩ := ne
  obtain ⟨v,g⟩ := halfOrigin e u z
  obtain ⟨y,ey⟩ := List.length_eq_one_iff.mp v
  subst xs
  simp only [List.mem_singleton] at u
  subst y
  left
  simp [forget,z,g]
#print axioms lastList
end Short2755.Primary.RootGame.Alias29.Reentry.Cover
