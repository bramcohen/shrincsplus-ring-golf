import Uniform2754WorkerThreeSeed
import Uniform2754WorkerThreeSparse

namespace Uniform2754.ThreeFold
open BlockFold Finset

abbrev LastTable := ℕ → ℕ → ℕ → ℚ

abbrev Bank := Array (Array (Array ℚ))

/-- Precompute the terminal simplex once for all three dates. -/
def prepare (H : ℕ) (R : Rates) (terminal : ℕ → ℕ → ℚ) : Bank :=
  Array.ofFn fun i : Fin (H+1) => Array.ofFn fun x : Fin (H-i.val+1) =>
    Array.ofFn fun y : Fin (H-i.val-x.val+1) => last H R terminal i x y

def readBank (v : Bank) (i x y : ℕ) : ℚ :=
  ((v[i]?.getD #[])[x]?.getD #[])[y]?.getD 0

theorem read_prepare (H : ℕ) (R : Rates) (terminal : ℕ → ℕ → ℚ)
    (i x y : ℕ) (h : i+x+y ≤ H) :
    readBank (prepare H R terminal) i x y = last H R terminal i x y := by
  have hi : i < H+1 := by omega
  have hx : x < H-i+1 := by omega
  have hy : y < H-i-x+1 := by omega
  simp [readBank, prepare, hi, hx, hy]

def padded (H : ℕ) (V : LastTable) : Values := fun s =>
  let w := s.1
  if w.k+s.2+w.x ≤ H ∧ w.y = 0 ∧ w.z = 0 ∧ w.tx+w.ty+w.tz = 0 then
    V w.k s.2 w.x
  else 0

theorem prepared (H : ℕ) (R : Rates) (terminal : ℕ → ℕ → ℚ) :
    padded H (readBank (prepare H R terminal)) = kernel H R 32 (seed H terminal) := by
  funext s
  rcases s with ⟨⟨k,B,C,D,t,u,v⟩,A⟩
  by_cases h : k+A+B ≤ H ∧ C = 0 ∧ D = 0 ∧ t+u+v = 0
  · obtain ⟨h,rfl,rfl,ht⟩ := h
    obtain ⟨rfl,rfl,rfl⟩ : t = 0 ∧ u = 0 ∧ v = 0 := by omega
    exact (show padded H (readBank (prepare H R terminal)) (row k A B 0 0) = kernel H R 32 (seed H terminal) (row k A B 0 0) by
      rw [last_eq H R terminal k A B h]
      simp [padded, row, h, read_prepare H R terminal k A B h])
  · simp only [padded, h, if_false, kernel]
    split
    · grind
    · rfl

/-- In the next contraction all nonzero inputs have c=d=0. -/
def secondU (H : ℕ) (V : LastTable) : Table := fun i L x y z =>
  if z = 0 ∧ i+x+(y+L) ≤ H then
    (L.factorial : ℚ) * (y+L).choose L * V i x (y+L)
  else 0

theorem secondU_eq (H : ℕ) (V : LastTable) : secondU H V = contract (padded H V) := by
  funext i L x y z
  unfold contract secondU
  rw [sum_eq_single_of_mem L (mem_range.mpr (by omega))]
  · rw [Nat.sub_self, Nat.add_zero, sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    by_cases hz : z = 0
    · subst z
      simp [padded, row, phi]
    · simp [padded, row, hz]
    · intro c _ hc
      simp [padded, row, hc]
  · intro j hj hjL
    have := mem_range.mp hj
    refine sum_eq_zero fun c _ => ?_
    have h : ¬ (i+x+(y+j) ≤ H ∧ c = 0 ∧ z+(L-j)-c = 0 ∧ True) := by omega
    simp only [padded, row, h, if_false, mul_zero]

@[noinline] def fromBank (q j : ℕ) (R : Rates) (pre : ℕ → ℕ → ℚ) (v : Bank) :=
  price (q+1) j pre (assemble (q+2) R 28 (secondU (q+2) (readBank v)))

def pairPrice (q j : ℕ) (R : Rates) (pre terminal : ℕ → ℕ → ℚ) :=
  fromBank q j R pre (prepare (q+2) R terminal)

theorem pairPrice_eq (q j : ℕ) (R : Rates) (pre terminal : ℕ → ℕ → ℚ)
    (hj : 24 ≤ j ∧ j < 28) : pairPrice q j R pre terminal = direct q j R pre terminal := by
  have hb : blocks j = [32,28] := by
    simp [blocks, show j < 32 by omega, hj.2, not_lt.mpr hj.1, show ¬ j < 20 by omega]
  rw [pairPrice, fromBank, secondU_eq, prepared, assemble_eq, direct, hb]
  rfl

#print axioms pairPrice_eq
end Uniform2754.ThreeFold
