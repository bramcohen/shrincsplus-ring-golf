import Uniform2754WorkerCoverPack
import Uniform2754HighSourceProducer
/-! Bridge between Cover.routes at height 11 (tiles, ℤ positions) and EndCoverDP's arcs
(ℕ positions): the tile at level j over position r is arc j (indexAt r j). -/
namespace Uniform2754.EndCoverDP.Pack
open Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Short2755.Primary.RootGame.Alias29.Geometry

theorem tileArc (r j : ℕ) (hr : r < 2048) (hj : j < 11) :
    Cover.tile 11 (r:ℤ) j = (j, ((indexAt r j : ℕ) : ℤ)) ∧
    Cover.L 11 j (Cover.tile 11 (r:ℤ) j).2 = ((arc j (indexAt r j)).a : ℤ) ∧
    Cover.R 11 j (Cover.tile 11 (r:ℤ) j).2 = ((arc j (indexAt r j)).b : ℤ) := by
  interval_cases j <;>
    simp only [Cover.tile, Cover.L, Cover.R, size, indexAt, arc, Nat.shiftRight_eq_div_pow] <;>
    norm_num <;> omega

/-- The review weight of one tile used as an alias step. -/
def tileWeight (z : Cover.Tile) : ℕ := EndCovers.arcWeight z.1 z.2.toNat

/-- Weighted number of ways to mark exactly `c` tiles of `g` as alias steps. -/
def wt : ℕ → List Cover.Tile → ℕ
  | c, [] => if c = 0 then 1 else 0
  | c, z :: g => wt c g + (match c with | 0 => 0 | c'+1 => tileWeight z * wt c' g)

theorem wt_long : ∀ (g : List Cover.Tile) (c : ℕ), g.length < c → wt c g = 0
  | [], c, h => by simp only [wt]; simp at h; simp [show c ≠ 0 by omega]
  | z :: g, c, h => by
      simp only [List.length_cons] at h
      simp only [wt]
      rw [wt_long g c (by omega)]
      cases c with
      | zero => omega
      | succ c => simp only; rw [wt_long g c (by omega)]; simp

theorem routes_length {cap n : ℕ} {l r : ℤ} {g : List Cover.Tile}
    (h : g ∈ Cover.routes 11 cap n l r) : g.length = n := by
  induction n generalizing l r g with
  | zero =>
    rw [Cover.routes] at h
    split at h <;> simp_all
  | succ n ih =>
    rw [Cover.routes, List.mem_flatMap] at h
    obtain ⟨i,_,hi⟩ := h
    split at hi
    · obtain ⟨g',hg',rfl⟩ := List.mem_map.mp hi
      simp [ih hg']
    · simp at hi

def wtCons (z : Cover.Tile) (c : ℕ) (x : List Cover.Tile) : ℕ :=
  wt c x + (match c with
    | 0 => 0
    | c'+1 => tileWeight z * wt c' x)

theorem wt_cons (z : Cover.Tile) (c : ℕ) (x : List Cover.Tile) : wt c (z :: x) = wtCons z c x := by
  cases c <;> rfl

def prevOf (l : ℤ) : Option ℕ := if l < 0 then none else some l.toNat

theorem foldl_sum (f : Arc → ℕ) (l : List Arc) (x : ℕ) :
    l.foldl (fun a A => a + f A) x = x + (l.map f).sum := by
  induction l generalizing x with
  | nil => simp
  | cons A t ih => rw [List.foldl_cons, ih]; simp; omega

theorem sum_flatMap {α β : Type} (l : List α) (F : α → List β) (f : β → ℕ) :
    ((l.flatMap F).map f).sum = (l.map fun a => ((F a).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, ih]

theorem listRange (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

/-- Routes of height 11 weighted by their alias markings are counted by `countFrom`. -/
theorem routeSum (cap : ℕ) (hcap : cap ≤ 11) : ∀ (n : ℕ) (l : ℤ) (r c k fuel : ℕ),
    -1 ≤ l → r ≤ 2048 → n = c + k → n < fuel →
    ((Cover.routes 11 cap n l r).map (wt c)).sum ≤ countFrom fuel (prevOf l) r c k := by
  intro n
  induction n with
  | zero =>
    intro l r c k fuel hl hr hn hf
    obtain ⟨f,rfl⟩ : ∃ f, fuel = f+1 := ⟨fuel-1,by omega⟩
    obtain ⟨rfl,rfl⟩ : c = 0 ∧ k = 0 := by omega
    rw [Cover.routes]
    split_ifs with h0
    · have e : r = 2048 := by simp [size] at h0; omega
      subst e
      rw [countFrom]
      simp [wt]
    · simp
  | succ n ih =>
    intro l r c k fuel hl hr hn hf
    obtain ⟨f,rfl⟩ : ∃ f, fuel = f+1 := ⟨fuel-1,by omega⟩
    by_cases h2 : r = 2048
    · have no : ∀ i, ¬ Cover.legal 11 l (r:ℤ) i := by
        intro i h
        have u := h.2.2
        have v : Cover.R 11 i (Cover.tile 11 (r:ℤ) i).2 ≤ size 11 := by
          unfold Cover.R; exact min_le_left _ _
        have s : size 11 = 2048 := by norm_num [size]
        omega
      have e : ∀ L : List ℕ, L.flatMap (fun _ => ([] : List (List Cover.Tile))) = [] := by
        intro L; induction L <;> simp_all [List.flatMap_cons]
      rw [Cover.routes]
      simp only [no, if_false, e]
      simp
    have hr' : r < 2048 := by omega
    rw [countFrom]
    all_goals try exact h2
    rw [if_neg (by omega), arcsAt_fast hr', foldl_sum, zero_add, List.map_map,
      listRange, Cover.routes, sum_flatMap, listRange]
    refine le_trans (Finset.sum_le_sum fun j hj => ?_)
      (Finset.sum_le_sum_of_subset (Finset.range_mono hcap))
    have hj' : j < 11 := by simp at hj; omega
    obtain ⟨t1,t2,t3⟩ := tileArc r j hr' hj'
    have inside := (uniqueIndex r j (indexAt r j) hr' hj').mpr rfl
    set A := arc j (indexAt r j) with hA
    have guard : Cover.legal 11 l (r:ℤ) j ↔ (prevOf l).all (fun p => decide (p < A.a)) = true := by
      unfold Cover.legal
      simp only [t2, t3]
      unfold prevOf
      split_ifs with hl0
      · simp; omega
      · simp; omega
    simp only [Function.comp]
    by_cases g : Cover.legal 11 l (r:ℤ) j
    · rw [if_pos g, if_pos (guard.mp g), t3, t1]
      rw [List.map_map, show (wt c ∘ fun x => (j, ((indexAt r j : ℕ) : ℤ)) :: x) =
        wtCons (j, ((indexAt r j : ℕ) : ℤ)) c from funext fun x => wt_cons _ _ _]
      unfold wtCons
      rw [List.sum_map_add]
      have bb : A.b ≤ 2048 := min_le_left _ _
      have pr : prevOf ((r:ℕ):ℤ) = some r := by simp [prevOf]
      apply add_le_add
      · cases k with
        | zero =>
          apply le_of_eq
          rw [List.sum_eq_zero]
          intro y hy
          obtain ⟨g',hg',rfl⟩ := List.mem_map.mp hy
          exact wt_long g' c (by rw [routes_length hg']; omega)
        | succ k =>
          have := ih (r:ℤ) A.b c k f (by omega) bb (by omega) (by omega)
          rw [pr] at this
          exact this
      · cases c with
        | zero => simp
        | succ c =>
          simp only
          rw [List.sum_map_mul_left]
          have tw : tileWeight (j, ((indexAt r j : ℕ) : ℤ)) = A.v := by
            simp [tileWeight, hA, arc]
          rw [tw]
          split_ifs with v0
          · rw [show A.v = 0 from v0, zero_mul]
          · have := ih (r:ℤ) A.b c k f (by omega) bb (by omega) (by omega)
            rw [pr] at this
            exact Nat.mul_le_mul_left _ this
    · rw [if_neg g]
      simp only [List.map_nil, List.sum_nil]
      exact Nat.zero_le _

#print axioms routeSum

theorem toFinset_sum_le {α : Type} [DecidableEq α] (f : α → ℕ) (l : List α) :
    ∑ x ∈ l.toFinset, f x ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases h : a ∈ t.toFinset
    · rw [Finset.insert_eq_of_mem h]; omega
    · rw [Finset.sum_insert h]; omega

/-- The class-8 templates of size `m`, each weighted by its alias markings with `c` aliases,
sum to at most the review's cover count with `c` aliases and `m - c` fresh labels. -/
theorem templatesAlias (c m : ℕ) (hc : c ≤ m) (hm : m < 2048) :
    ∑ g ∈ _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.templates 11 m,
      wt c g ≤ coverCount c (m - c) := by
  unfold _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.templates
  refine (toFinset_sum_le _ _).trans ?_
  have := routeSum (min 11 (m-1)) (min_le_left _ _) m (-1) 0 c (m-c) 2048
    (le_refl _) (by omega) (by omega) hm
  simpa [prevOf, coverCount] using this

#print axioms templatesAlias
#print axioms tileArc
#print axioms wt_long
#print axioms routes_length
#print axioms wt_cons
#print axioms foldl_sum
#print axioms sum_flatMap
#print axioms listRange
#print axioms toFinset_sum_le
end Uniform2754.EndCoverDP.Pack
