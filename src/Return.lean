import Routes
namespace Return2049
open Finset

-- Pack a starting position and a three-bit leaf in m = 8*x+r.
-- The sibling pair at a level with stride s=4,2,1 is computed before reduction.
def touch (m s : ℕ) := (2*(m/(2*s)))%2049 < 8/s ∨ (2*(m/(2*s))+1)%2049 < 8/s
def active (m : ℕ) := touch m 4 ∨ touch m 2 ∨ touch m 1
def late (m : ℕ) := ((m/4)%2049, m%4)

theorem away (x k a : ℕ) (h : k*2049+a ≤ x) (g : x < (k+1)*2049) :
    ¬x%2049 < a := by
  have e : x = x-k*2049+k*2049 := by omega
  rw [e, Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  omega

theorem silent (m : ℕ) (h : (8 ≤ m ∧ m < 768) ∨ (15632 ≤ m ∧ m < 16392)) :
    ¬active m := by
  unfold active touch
  rcases h with h|h
  · simp only [not_or]; repeat' constructor
    all_goals apply away _ 0 <;> omega
  · simp only [not_or]; repeat' constructor
    all_goals first | (apply away _ 1 <;> omega) | (apply away _ 3 <;> omega) | (apply away _ 7 <;> omega)

theorem shallow (m : ℕ) (h : (8 ≤ m ∧ m < 6144) ∨ (10256 ≤ m ∧ m < 16392)) :
    ¬touch m 4 := by
  unfold touch
  rcases h with h|h
  · simp only [not_or]; repeat' constructor
    all_goals apply away _ 0 <;> omega
  · simp only [not_or]; repeat' constructor
    all_goals apply away _ 1 <;> omega

-- d is the nonzero post-departure difference. u omits the current
-- target digit. The helper suffix v includes its current digit.
def start (d : ℤ) (s u : ℕ) : ℕ :=
  ((if d < 0 then (16392:ℤ) else 0) + d*s - 8*u).toNat

theorem early (d : ℤ) (hd : -11 ≤ d ∧ d ≤ 11 ∧ d ≠ 0)
    (s u v : ℕ) (hs : s=8 ∨ s=64) (hu : 8*u < s) (hv : v < s) :
    ¬active (start d s u + v) := by
  apply silent
  unfold start
  rcases hs with rfl|rfl <;> split <;> omega

def window (l : ℕ) := (8 ≤ l ∧ l ≤ 5632) ∨ (10256 ≤ l ∧ l ≤ 15880)
theorem third (d : ℤ) (hd : -11 ≤ d ∧ d ≤ 11 ∧ d ≠ 0)
    (u : ℕ) (hu : u < 64) : window (start d 512 u) := by
  unfold window start
  split <;> omega

def twin (l : ℕ) (v : Fin 512) (b : Fin 2) :=
  if b.val = 0 then l+v.val else if l < 8196 then l+v.val+8196 else l+v.val-8196

theorem twins (l : ℕ) (h : window l) (v : Fin 512) (b : Fin 2) :
    8 ≤ twin l v b ∧ twin l v b < 16392 ∧
    late (l+v.val) = late (twin l v b) ∧ ¬touch (l+v.val) 4 := by
  have hs : ¬touch (l+v.val) 4 := shallow _ (by unfold window at h; omega)
  unfold window at h
  unfold twin
  have add (x : ℕ) : late (x+8196) = late x := by
    unfold late
    rw [show (x+8196)/4 = x/4 + 2049 by omega,Nat.add_mod_right]
    exact Prod.ext rfl (by dsimp; omega)
  split_ifs
  · exact ⟨by omega,by omega,rfl,hs⟩
  · exact ⟨by omega,by omega,(add _).symm,hs⟩
  · refine ⟨by omega,by omega,?_,hs⟩
    simpa only [Nat.sub_add_cancel (show 8196 ≤ l+v.val by omega)] using add (l+v.val-8196)

theorem duplicate (l : ℕ) (h : window l) (f : ℕ → ℚ)
    (hn : ∀ i, 0 ≤ f i)
    (hm : ∀ x y, ¬touch x 4 → late x = late y → f x ≤ f y) :
    2 * (∑ v : Fin 512, f (l+v.val)) ≤ ∑ m ∈ Ico 8 16392, f m := by
  let t : Fin 2 × Fin 512 → ℕ := fun z => twin l z.2 z.1
  have hi : Function.Injective t := by
    rintro ⟨b,v⟩ ⟨c,w⟩ e
    simp only [t,twin] at e
    simp only [Prod.mk.injEq,Fin.ext_iff]
    unfold window at h
    split_ifs at e <;> omega
  calc
    _ = ∑ z : Fin 2 × Fin 512, f (l+z.2.val) := by
      rw [Fintype.sum_prod_type]; simp
    _ ≤ ∑ z : Fin 2 × Fin 512, f (t z) := by
      apply sum_le_sum
      intro z _
      have a := twins l h z.2 z.1
      exact hm _ _ a.2.2.2 a.2.2.1
    _ = ∑ m ∈ univ.image t, f m := (sum_image hi.injOn).symm
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro m e
        obtain ⟨z,_,rfl⟩ := mem_image.mp e
        have a := twins l h z.2 z.1
        exact mem_Ico.mpr ⟨a.1,a.2.1⟩
      · exact fun i _ _ => hn i
#print axioms early
#print axioms third
#print axioms duplicate
end Return2049
