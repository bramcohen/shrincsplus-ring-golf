import Alias29CoverSteps
namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 1700000
set_option maxRecDepth 14000

theorem legal_coord {h i : ℕ} (hi : i < h) {l r : ℤ} (p : legal h l r i) :
    0 ≤ (tile h r i).2 ∧ (tile h r i).2 ≤ size i := by
  let d := size (h-i-1)
  have hd : 1 ≤ d := size_pos _
  have hd' : 0 < 2*d := by omega
  have hr : 0 ≤ r := le_trans (le_max_left _ _) p.2.1
  have htop : r < size h := (lt_min_iff.mp p.2.2).1
  have eq : size h = size i * (2*d) := by
    unfold d
    rw [← size_succ,← size_add,show i+(h-i-1+1) = h by omega]
  rw [eq] at htop
  change 0 ≤ (r+d)/(2*d) ∧ (r+d)/(2*d) ≤ size i
  refine ⟨Int.ediv_nonneg (by omega) (by omega),?_⟩
  have lt := (Int.ediv_lt_iff_lt_mul hd').mpr
    (show r+d < (size i+1)*(2*d) by rw [add_mul,one_mul];omega)
  omega

theorem route_bounds {h cap n : ℕ} (lim : cap ≤ h) {l r : ℤ} {g : List Tile}
    (hg : g ∈ routes h cap n l r) :
    g.length = n ∧ ∀ z ∈ g, z.1 < cap ∧ 0 ≤ z.2 ∧ z.2 ≤ size z.1 := by
  induction n generalizing l r g with
  | zero =>
    rw [routes] at hg
    split at hg
    · simp only [List.mem_singleton] at hg
      subst g
      simp
    simp at hg
  | succ n ih =>
    rw [routes,List.mem_flatMap] at hg
    obtain ⟨i,hi,hh⟩ := hg
    rw [List.mem_range] at hi
    split at hh
    next p =>
      obtain ⟨ys,hys,rfl⟩ := List.mem_map.mp hh
      obtain ⟨lg,b⟩ := ih hys
      refine ⟨by simp [lg],?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|u
      · exact ⟨hi,legal_coord (lt_of_lt_of_le hi lim) p⟩
      exact b z u
    simp at hh

#print axioms route_bounds
end Short2755.Primary.RootGame.Alias29.Reentry.Cover
