import Uniform2754WorkerClassEightWideDigits
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Wide
open Finset
set_option exponentiation.threshold 10000
set_option maxHeartbeats 1500000

def Valid (lo : ℤ) (row : Row) : Prop :=
  ∀ l r, lo ≤ r → r ≤ width 11 → row l r = packed l r 80

theorem step_valid (l r : ℤ) {next : Row} (h : Valid (r+1) next) :
    step next l r = packed l r 80 := by
  rw [step, levels_eq, recurrence l r 79]
  refine congrArg (fun x => (if r = width 11 then 1 else 0) + radix * x) ?_
  apply sum_congr rfl
  intro i _
  by_cases e : legal l r i
  · rw [if_pos e, if_pos e, lookup_eq, h r (right r i) (by have := e.2.2; omega)
      (min_le_left _ _), low _ _ 79 80 (by decide) (by decide)]
  rw [if_neg e, if_neg e]

theorem block_valid (n : ℕ) (lo : ℤ) (next : Row)
    (h : Valid (lo + 2^n) next) : Valid lo (block n lo next) := by
  induction n generalizing lo next with
  | zero =>
    simp only [pow_zero] at h
    intro l r hr hr'
    rw [block]
    dsimp only
    split
    · exact h l r (by omega) hr'
    · have he : r = lo := by omega
      subst r
      exact step_valid l lo h
  | succ n ih =>
    rw [pow_succ] at h
    have hu : Valid (lo + 2^n) (block n (lo + 2^n) next) := by
      apply ih
      rwa [show lo + 2^n + 2^n = lo + 2^n * 2 by omega]
    intro l r hr hr'
    rw [block]
    dsimp only
    split
    · exact hu l r (by omega) hr'
    · exact ih lo _ hu l r hr hr'

theorem terminal_valid : Valid (0 + 2^11) (fun _ _ => 1) := by
  intro l r hr hr'
  have he : r = width 11 := le_antisymm hr' (by simpa [width] using hr)
  subst r
  have hn (i : ℕ) : ¬legal l (width 11) i :=
    fun e => (not_lt_of_ge (min_le_left _ _)) e.2.2
  rw [recurrence _ _ 79]
  simp [hn]

theorem packed_eq : packed (-1) 0 80 = value :=
  (block_valid 11 0 _ terminal_valid (-1) 0 le_rfl (by decide)).symm.trans checked

def shapeCount (m : ℕ) := digit value m

theorem shapeCount_eq (m : ℕ) (hm : m ≤ 79) : shapeCount m = count m (-1) 0 := by
  rw [shapeCount, ← packed_eq, decode _ _ _ hm]

#print axioms shapeCount_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Wide
