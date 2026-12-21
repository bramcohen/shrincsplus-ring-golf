import Uniform2754OrderedReach
namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover.Reach
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

theorem edge {h : ℕ} (hh : 0 < h) {l r : ℤ} (p : legal h l r 0) :
    (l < 0 ∧ advance h 0 r = size (h-1)) ∨
    (size (h-1) ≤ r ∧ l < size (h-1) ∧ advance h 0 r = size h) := by
  obtain ⟨a,b⟩ := legal_coord hh p
  change (tile h r 0).2 ≤ 1 at b
  have d := size_pos (h-1)
  have eq : size h = 2 * size (h-1) := by
    rw [← size_succ,Nat.sub_add_cancel hh]
  rcases (show (tile h r 0).2 = 0 ∨ (tile h r 0).2 = 1 by omega) with z|z
  · left
    simp only [legal,advance,L,R,z,Nat.sub_zero] at p ⊢
    norm_num at p ⊢
    omega
  right
  simp only [legal,advance,L,R,z,Nat.sub_zero] at p ⊢
  norm_num at p ⊢
  omega

theorem at_end {h cap n : ℕ} {l : ℤ} {g : List Tile}
    (hg : g ∈ routes h cap n l (size h)) : n = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [routes,List.mem_flatMap] at hg
    obtain ⟨i,_,e⟩ := hg
    split at e
    next p => exact False.elim ((lt_irrefl _) (lt_min_iff.mp p.2.2).1)
    simp at e

/-- After the first half-width tile, the next tile cannot be the other
half if more than one step remains. Once past that step, the left
endpoint constraint excludes the right half permanently. -/
def front (h n : ℕ) (l r : ℤ) (f : Bool) (s d : ℕ) : Prop :=
  (0 ≤ l ∨ (l = -1 ∧ r = 0 ∧ s = 0 ∧ d = 0 ∧ 3 ≤ n)) ∧
  0 ≤ r ∧ (f = true → size (h-1) ≤ r ∧ (size (h-1) ≤ l ∨ 2 ≤ n))

def early (g : List Tile) := (g.filter fun z => decide (z.1 ≤ 4)).length

theorem impossible {h cap : ℕ} (hh : h = 10 ∨ h = 11) (hc : cap ≤ 9)
    {n : ℕ} {g : List Tile} {l r : ℤ} {s d : ℕ} {f : Bool}
    (p : front h n l r f s d) (q : r ≤ upper h f s d)
    (budget : s + d + n ≤ 10) (few : s + early g ≤ 2)
    (hg : g ∈ routes h cap n l r) : False := by
  induction n generalizing g l r f s d with
  | zero =>
    have z := (checked hh f ⟨s,by omega⟩ ⟨d,by omega⟩ (by dsimp;omega)).1
    rw [routes] at hg
    split at hg
    · change upper h f s d < size h at z
      omega
    simp at hg
  | succ n ih =>
    obtain ⟨e,a,b⟩ := checked hh f ⟨s,by omega⟩ ⟨d,by omega⟩ (by dsimp;omega)
    dsimp only at a b
    rw [routes,List.mem_flatMap] at hg
    obtain ⟨i,hi,v⟩ := hg
    rw [List.mem_range] at hi
    split at v
    next legal =>
      obtain ⟨ys,t,rfl⟩ := List.mem_map.mp v
      change ys ∈ routes h cap n r (advance h i r) at t
      have small : s + young i + early ys ≤ 2 := by
        by_cases w : i ≤ 4 <;> simp [early,tile,w,young] at few ⊢ <;> omega
      rcases p with ⟨pl,pr,pf⟩
      by_cases ii : i = 0
      · subst i
        have one : young 0 = 1 := rfl
        rcases edge (by omega) legal with ⟨neg,u⟩ | ⟨half,lt,u⟩
        · obtain ⟨_,_,rfl,rfl,len⟩ := pl.resolve_left (by omega)
          rw [u] at t
          refine ih (f:=true) (s:=1) (d:=0) ?_ ?_ (by omega) (by omega) t
          · have := size_pos (h-1)
            exact ⟨Or.inl pr,by omega,fun _ => ⟨le_rfl,Or.inr (by omega)⟩⟩
          rcases hh with rfl|rfl <;> decide
        rw [u] at t
        have last := at_end t
        cases f
        · have r' := a (by omega) (by omega) rfl
          omega
        have := (pf rfl).2
        omega
      have len : young i + old i = 1 := by unfold young old;split <;> rfl
      have inc : r < advance h i r := legal.2.2
      refine ih (s:=s+young i) (d:=d+old i) (f:=f) ?_ ?_ (by omega) small t
      · exact ⟨Or.inl pr,by omega,fun w => ⟨le_trans (pf w).1 inc.le,Or.inl (pf w).1⟩⟩
      exact (mono h i q).trans (b ⟨i,by omega⟩ (by dsimp;omega) (by dsimp;omega) (by omega))
    simp at v

theorem three {h cap n : ℕ} (hh : h = 10 ∨ h = 11) (lim : cap ≤ 9)
    (lo : 3 ≤ n) (hi : n ≤ 10) {g : List Tile}
    (hg : g ∈ routes h cap n (-1) 0) : 3 ≤ early g := by
  by_contra bad
  refine impossible hh lim (f:=false) (s:=0) (d:=0) ?_ ?_ (by omega) (by omega) hg
  · exact ⟨Or.inr ⟨rfl,rfl,rfl,rfl,lo⟩,le_rfl,by simp⟩
  simp [upper]

#print axioms three
end Short2755.Primary.RootGame.Alias29.Reentry.Cover.Reach
