import Alias29PinSubcone
namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover
open Contacts _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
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
