import Alias29CoverSteps
/-! Shape facts for height-11 routes used by the return count: a tile with x = 0 can only be the
first tile, a tile reaching the right end (R = 2048) can only be the last, and the tiles of a
route are pairwise distinct. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover
open _root_.Short2755.Primary.RootGame.Alias29.Geometry

theorem routes_cons {cap n : ℕ} {l r : ℤ} {g : List Tile} (h : g ∈ routes 11 cap (n+1) l r) :
    ∃ i, legal 11 l r i ∧ ∃ rest ∈ routes 11 cap n r (R 11 i (tile 11 r i).2),
      g = tile 11 r i :: rest := by
  rw [routes, List.mem_flatMap] at h
  obtain ⟨i,_,hi⟩ := h
  split at hi
  · obtain ⟨rest,hr,rfl⟩ := List.mem_map.mp hi
    exact ⟨i,by assumption,rest,hr,rfl⟩
  · simp at hi

theorem routes_nil {cap n : ℕ} {l r : ℤ} {g : List Tile} (h : g ∈ routes 11 cap n l r) :
    g = [] ↔ n = 0 := by
  cases n with
  | zero => rw [routes] at h; split at h <;> simp_all
  | succ n => obtain ⟨i,_,rest,_,rfl⟩ := routes_cons h; simp

/-- After the first step the left boundary is nonnegative, so no later tile has x = 0. -/
theorem noZero {cap n : ℕ} {l r : ℤ} (hl : 0 ≤ l) {g : List Tile}
    (h : g ∈ routes 11 cap n l r) : ∀ t ∈ g, t.2 ≠ 0 := by
  induction n generalizing l r g with
  | zero => rw [routes] at h; split at h <;> simp_all
  | succ n ih =>
    obtain ⟨i,lg,rest,hr,rfl⟩ := routes_cons h
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · intro z
      have := lg.1
      unfold L at this
      rw [z] at this
      have sp := size_pos (11-i-1)
      simp at this
      omega
    · exact ih (le_trans hl (le_trans (le_of_lt lg.1) lg.2.1)) hr t ht

/-- Positions never pass the right end: from r = 2048 no further step is legal. -/
theorem endStop {cap n : ℕ} {l : ℤ} {g : List Tile} (h : g ∈ routes 11 cap n l (size 11)) :
    g = [] := by
  cases n with
  | zero => rw [routes] at h; simp_all
  | succ n =>
    obtain ⟨i,lg,_,_,_⟩ := routes_cons h
    have u := lg.2.2
    have v : R 11 i (tile 11 (size 11) i).2 ≤ size 11 := by unfold R; exact min_le_left _ _
    omega

/-- A tile whose right end is the boundary is the last tile. -/
theorem endLast {cap n : ℕ} {l r : ℤ} {g : List Tile} (h : g ∈ routes 11 cap n l r) :
    ∀ g₁ t g₂, g = g₁ ++ t :: g₂ → R 11 t.1 t.2 = size 11 → g₂ = [] := by
  induction n generalizing l r g with
  | zero => intro g₁ t g₂ e; rw [routes] at h; split at h <;> simp_all
  | succ n ih =>
    obtain ⟨i,lg,rest,hr,rfl⟩ := routes_cons h
    intro g₁ t g₂ e hR
    cases g₁ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at e
      obtain ⟨rfl,rfl⟩ := e
      have e1 : (tile 11 r i).1 = i := rfl
      rw [e1] at hR
      rw [hR] at hr
      exact endStop hr
    | cons a g₁ =>
      simp only [List.cons_append, List.cons.injEq] at e
      exact ih hr g₁ t g₂ e.2 hR


/-- Every tile of a route starts strictly right of the left boundary. -/
theorem routes_lower {cap n : ℕ} {l r : ℤ} {g : List Tile} (h : g ∈ routes 11 cap n l r) :
    ∀ t ∈ g, l < L 11 t.1 t.2 := by
  induction n generalizing l r g with
  | zero => rw [routes] at h; split at h <;> simp_all
  | succ n ih =>
    obtain ⟨i,lg,rest,hr,rfl⟩ := routes_cons h
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact lg.1
    · exact lt_trans (lt_of_lt_of_le lg.1 lg.2.1) (ih hr t ht)

/-- Left ends strictly increase along a route, so its tiles are distinct. -/
theorem routes_pairwise {cap n : ℕ} {l r : ℤ} {g : List Tile} (h : g ∈ routes 11 cap n l r) :
    g.Pairwise (fun s t => L 11 s.1 s.2 < L 11 t.1 t.2) := by
  induction n generalizing l r g with
  | zero => rw [routes] at h; split at h <;> simp_all
  | succ n ih =>
    obtain ⟨i,lg,rest,hr,rfl⟩ := routes_cons h
    refine List.pairwise_cons.mpr ⟨fun t ht => ?_,ih hr⟩
    exact lt_of_le_of_lt lg.2.1 (routes_lower hr t ht)

theorem routes_nodup {cap n : ℕ} {l r : ℤ} {g : List Tile} (h : g ∈ routes 11 cap n l r) :
    g.Nodup :=
  (routes_pairwise h).imp fun {s t} q e => by rw [e] at q; exact lt_irrefl _ q

/-- The right-end tile of level i ≤ 10 reaches the boundary. -/
theorem rightEnd {i : ℕ} (hi : i ≤ 10) : R 11 i (size i) = size 11 := by
  unfold R
  apply min_eq_left
  have e : size i * size (11-i-1) = size 10 := by
    rw [← size_add]; congr 1; omega
  have p := size_pos (11-i-1)
  have s : size 11 = 2 * size 10 := by rw [show (11:ℕ) = 10+1 from rfl, size_succ]
  rw [s, ← e]
  nlinarith

#print axioms routes_cons
#print axioms routes_nil
#print axioms noZero
#print axioms endStop
#print axioms endLast
#print axioms routes_lower
#print axioms routes_pairwise
#print axioms routes_nodup
#print axioms rightEnd
end Short2755.Primary.RootGame.Alias29.Reentry.Cover
