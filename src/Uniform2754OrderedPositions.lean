import Uniform2754OrderedRouteBounds
namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 1700000
set_option maxRecDepth 14000


private theorem before_end {h cap n : ℕ} {l r : ℤ} {g : List Tile}
    (hg : g ∈ routes h cap (n+1) l r) : r < size h := by
  rw [routes,List.mem_flatMap] at hg
  obtain ⟨i,_,p⟩ := hg
  split at p
  next ok => exact (lt_min_iff.mp ok.2.2).1
  simp at p

theorem positions {h cap n : ℕ} (lim : cap ≤ h) {l r : ℤ} {g : List Tile}
    (hg : g ∈ routes h cap n l r) (a : Fin g.length) :
    ((0 ≤ l ∨ a.val ≠ 0) → 0 < (g.get a).2) ∧
      (a.val+1 ≠ g.length → (g.get a).2 < size (g.get a).1) := by
  induction n generalizing g l r with
  | zero =>
    have len := (route_bounds lim hg).1
    have := a.isLt
    omega
  | succ n ih =>
    rw [routes,List.mem_flatMap] at hg
    obtain ⟨i,hi,s⟩ := hg
    have lt := lt_of_lt_of_le (List.mem_range.mp hi) lim
    split at s
    next p =>
      obtain ⟨ys,hys,rfl⟩ := List.mem_map.mp s
      have len := (route_bounds lim hys).1
      have nn : 0 ≤ r := le_trans (le_max_left _ _) p.2.1
      cases a using Fin.cases with
      | zero =>
        change ((0 ≤ l ∨ (0:ℕ) ≠ 0) → 0 < (tile h r i).2) ∧
          (0+1 ≠ (tile h r i :: ys).length → (tile h r i).2 < size i)
        let x := (tile h r i).2
        let d := size (h-i-1)
        have hd : 1 ≤ d := size_pos _
        constructor
        · intro u
          have u' : 0 < max 0 ((2*x-1)*d) := lt_of_le_of_lt (by omega : 0 ≤ l) p.1
          by_contra! bad
          have b := Int.mul_nonpos_of_nonpos_of_nonneg (by omega : 2*x-1 ≤ 0) (by omega : 0 ≤ d)
          omega
        intro ne
        rw [List.length_cons,len] at ne
        obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        have b : min (size h) ((2*x+1)*d) < size h := before_end hys
        have eq : size h = 2*size i*d := by
          unfold d
          rw [←size_succ,←size_add,show i+1+(h-i-1)=h by omega]
        rw [eq] at b
        by_contra! bad
        have q := Int.mul_le_mul_of_nonneg_right (by omega : 2*size i ≤ 2*x+1) (by omega : 0 ≤ d)
        omega
      | succ a =>
        have z := ih hys a
        simp only [Fin.val_succ,List.length_cons]
        exact ⟨fun _ => z.1 (.inl nn),fun q => z.2 (by omega)⟩
    simp at s
#print axioms positions
end Short2755.Primary.RootGame.Alias29.Reentry.Cover
