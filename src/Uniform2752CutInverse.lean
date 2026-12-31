import Uniform2754IncompleteBlockFold

namespace Uniform2754.IncompleteBlockFold
open Finset BlockFold
set_option autoImplicit false

def readY (B : Block) (v : Mon) (s : Cut) (x : ℕ) :=
  min B.cap (if B.merge then s.u - (v.j - v.e + x) else s.c)

theorem target_sum (B : Block) (a : ℕ) (v : Mon) (s : Cut) (x : ℕ)
    (F : ℕ → ℕ → ℚ≥0) :
    (∑ y ∈ range (B.cap+1), ∑ z ∈ range (B.cap+1),
      if target B s.k a v x y z = s then F y z else 0) =
    let y := readY B v s x
    let z := min B.cap s.d
    if target B s.k a v x y z = s then F y z else 0 := by
  have hy : readY B v s x ∈ range (B.cap+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _))
  have hz : min B.cap s.d ∈ range (B.cap+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _))
  rw [sum_eq_single_of_mem _ hy]
  · rw [sum_eq_single_of_mem _ hz]
    intro z h ne
    refine if_neg fun hit => ne ?_
    rw [← hit]
    exact (Nat.min_eq_right (Nat.le_of_lt_succ (mem_range.mp h))).symm
  intro y h ne
  refine sum_eq_zero fun z _ => if_neg fun hit => ne ?_
  have le := Nat.le_of_lt_succ (mem_range.mp h)
  rw [← hit]
  cases e : B.merge <;> simp [readY, target, e, Nat.min_eq_right le]

def readTerm (B : Block) (g : Group) (T : Vec Cut ℚ≥0) (s : Cut)
    (a : ℕ) (good : Bool) (m : ℕ) (v : Mon) (x y z : ℕ) : ℚ≥0 :=
  if v.j + a ≤ B.cap ∧ v.l ≤ min g.hi (B.cap - a) ∧ s.k ≤ a ∧
      x + y + z + v.j + a ≤ B.cap then
    (∑ i ∈ range (a + 1), B.word good m s.k (a - s.k) i * returns B g T a v.l i x y z) * v.w
  else 0

def groupRead (B : Block) (g : Group) (T : Vec Cut ℚ≥0) (s : Cut) : ℚ≥0 :=
  ∑ a ∈ range (B.cap + 1), ∑ good : Bool, ∑ m ∈ range 16,
    ((g.mons good m a).map fun v =>
      ∑ x ∈ range (B.cap + 1),
        let y := readY B v s x
        let z := min B.cap s.d
        if target B s.k a v x y z = s then readTerm B g T s a good m v x y z else 0).sum

theorem groupValue_eq_read (B : Block) (g : Group) (T : Vec Cut ℚ≥0) (s : Cut) :
    groupValue B g T s = groupRead B g T s := by
  unfold groupValue groupRead
  refine sum_congr rfl fun a _ => sum_congr rfl fun good _ => sum_congr rfl fun m _ => ?_
  apply congrArg List.sum
  refine List.map_congr_left fun v _ => ?_
  refine sum_congr rfl fun x _ => ?_
  refine Eq.trans ?_ (target_sum B a v s x (readTerm B g T s a good m v x))
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  by_cases h : target B s.k a v x y z = s <;> simp only [h, and_true, and_false, if_true, if_false, readTerm]

#print axioms target_sum
#print axioms groupValue_eq_read
end Uniform2754.IncompleteBlockFold
