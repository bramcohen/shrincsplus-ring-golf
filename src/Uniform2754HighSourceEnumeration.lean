import Uniform2754HighSourceReduced
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Cover Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

def branches (a h cap : ℕ) : ℕ → ℤ → ℤ → List (List Tile)
  | 0,_,r => if r=size h then [[]] else []
  | n+1,l,r => (List.range cap).flatMap fun i =>
    if a ≤ i ∧ Cover.legal h l r i then
      let z := tile h r i
      (branches a h cap n r (R h i z.2)).map (z :: ·)
    else []

def countAt (a h cap : ℕ) : ℕ → ℤ → ℤ → ℕ
  | 0,_,r => if r=size h then 1 else 0
  | n+1,l,r => ((List.range cap).map fun i =>
    if a ≤ i ∧ Cover.legal h l r i then
      countAt a h cap n r (R h i (tile h r i).2)
    else 0).sum

theorem lengthBranches (a h cap n : ℕ) (l r : ℤ) :
    (branches a h cap n l r).length = countAt a h cap n l r := by
  induction n generalizing l r with
  | zero => simp [branches,countAt];split <;> rfl
  | succ n ih =>
    rw [branches,countAt,List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro j _
    split <;> simp [ih]

theorem includeRoutes {a h cap n : ℕ} {l r : ℤ} {g : List Tile}
    (e : g ∈ routes h cap n l r) (later : ∀ z ∈ g, a≤z.1) :
    g ∈ branches a h cap n l r := by
  induction n generalizing l r g with
  | zero => simpa only [routes,branches] using e
  | succ n ih =>
    rw [routes] at e
    obtain ⟨j,hj,u⟩ := List.mem_flatMap.mp e
    split at u
    next ok =>
      obtain ⟨gs,v,rfl⟩ := List.mem_map.mp u
      have f : a≤j := later (tile h r j) (by simp)
      rw [branches]
      apply List.mem_flatMap.mpr
      refine ⟨j,hj,?_⟩
      rw [if_pos (And.intro f ok)]
      exact List.mem_map.mpr ⟨gs,ih v (fun z hz => later z (by simp [hz])),rfl⟩
    next => simp at u

open scoped Classical
theorem routeCard (k : Fin 3) (i h m : ℕ) :
    (widthRoutes k i h m).card ≤ countAt (minAge k i) h (min h (m-1)) m (-1) 0 := by
  rw [←lengthBranches]
  refine (card_le_card ?_).trans (List.toFinset_card_le _)
  intro g hg
  obtain ⟨e,t⟩ := mem_filter.mp hg
  exact List.mem_toFinset.mpr (includeRoutes (List.mem_toFinset.mp e)
    (fun z hz => ageFloor k i z.1 (t z hz)))
#print axioms routeCard
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
