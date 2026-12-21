import Uniform2754OrderedRouteBounds
namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
variable {h cap i n : ℕ} {l r x : ℤ} {g : List Tile}

theorem rightLimit (hi : i < h) (bound : x ≤ size i) :
    R h i x = size h ↔ x = size i := by
  let d := size (h-i-1)
  have hd : 0 < d := by have : 1 ≤ d := size_pos _;omega
  have eq : size h = (2*size i)*d := by
    unfold d
    rw [mul_assoc,←size_add,show i+(h-i-1)=h-1 by omega,←size_succ,
      show h-1+1=h by omega]
  rw [R,min_eq_left_iff]
  rw [eq]
  change (2*size i)*d ≤ (2*x+1)*d ↔ _
  rw [mul_le_mul_iff_left₀ hd]
  omega

theorem routeZero (hg : g ∈ routes h cap n l r) :
    g.length = 0 ↔ r = size h := by
  cases n with
  | zero =>
    rw [routes] at hg
    split at hg
    next e =>
      rw [List.mem_singleton] at hg
      subst g
      simp [e]
    simp at hg
  | succ n =>
    rw [routes,List.mem_flatMap] at hg
    obtain ⟨i,_,a⟩ := hg
    split at a
    next p =>
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp a
      have lt := (lt_min_iff.mp p.2.2).1
      simp [ne_of_lt lt]
    simp at a

theorem rightTile (lim : cap ≤ h) (hg : g ∈ routes h cap n l r) (b : Fin g.length) :
    (g.get b).2 = size (g.get b).1 ↔ b.val+1 = g.length := by
  induction n generalizing l r g with
  | zero =>
    have := (route_bounds lim hg).1
    omega
  | succ n ih =>
    rw [routes,List.mem_flatMap] at hg
    obtain ⟨i,hi,a⟩ := hg
    have bnd := lt_of_lt_of_le (List.mem_range.mp hi) lim
    split at a
    next p =>
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp a
      refine Fin.cases ?_ (fun j => ?_) b
      · have eq := (rightLimit bnd (legal_coord bnd p).2).symm.trans (routeZero hu).symm
        change (tile h r i).2 = size i ↔ 0+1 = u.length+1
        exact eq.trans (by omega)
      obtain ⟨j,hj⟩ := j
      change (u.get ⟨j,hj⟩).2 = size (u.get ⟨j,hj⟩).1 ↔ j+1+1 = u.length+1
      rw [Nat.succ.injEq]
      exact ih hu ⟨j,hj⟩
    simp at a
#print axioms rightTile
end Short2755.Primary.RootGame.Alias29.Reentry.Cover
