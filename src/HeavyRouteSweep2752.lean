import HeavyRouteStep2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace RouteDigits

open Cover
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Reentry.Uniform2754.HighSource

-- Balanced subdivision as in LateCount.Wide, at variable height.
def block (h : ℕ) (F : ℕ → ℕ) : ℕ → ℤ → Row → Row
  | 0, lo, next => fun l r => if lo < r then next l r else step h F next l r
  | n+1, lo, next =>
    let mid := lo + 2^n
    let upper := block h F n mid next
    fun l r => if mid ≤ r then upper l r else block h F n lo upper l r

variable {h : ℕ} {F : ℕ → ℕ}

theorem block_valid (ok : fits h F) (n : ℕ) (lo : ℤ) (next : Row)
    (v : Valid h F (lo + 2^n) next) : Valid h F lo (block h F n lo next) := by
  induction n generalizing lo next with
  | zero =>
    simp only [pow_zero] at v
    intro l r hr hr'
    rw [block]
    dsimp only
    split
    · exact v l r (by omega) hr'
    · have e : r = lo := by omega
      subst r
      exact step_valid ok l lo v
  | succ n ih =>
    rw [pow_succ] at v
    have hu : Valid h F (lo + 2^n) (block h F n (lo + 2^n) next) := by
      apply ih
      rwa [show lo + 2^n + 2^n = lo + 2^n * 2 by omega]
    intro l r hr hr'
    rw [block]
    dsimp only
    split
    · exact hu l r (by omega) hr'
    · exact ih lo _ hu l r hr hr'

theorem terminal (h : ℕ) (F : ℕ → ℕ) : Valid h F (0 + 2^h) (fun _ _ => 0) := by
  intro l r a b
  have e : r = size h := le_antisymm b (by simpa [size] using a)
  subst r
  have no (i : ℕ) : ¬Cover.legal h l (size h) i :=
    fun u => (not_lt_of_ge (min_le_left _ _)) u.2.2
  rw [recurrence _ _ _ _ 44,fee]
  simp [no]

def sweep (h : ℕ) (F : ℕ → ℕ) := block h F h 0 (fun _ _ => 0) (-1) 0

theorem sweep_eq (ok : fits h F) (m : ℕ) (hm : m < 45) :
    digit (sweep h F) m = fee h F m (-1) 0 := by
  rw [sweep,block_valid ok h 0 _ (terminal h F) (-1) 0 le_rfl
    (by unfold size; positivity),decode ok _ _ _ hm]

theorem sweep_le (ok : fits h F) (d : ℕ) (lo : 0 < d) (hi : d ≤ 45) :
    ∑ g ∈ templates h d, F (generation g) ≤ digit (sweep h F) (d-1) := by
  cases d with
  | zero => omega
  | succ m =>
    rw [Nat.succ_sub_one,sweep_eq ok m hi]
    exact templates_le h m F

#print axioms block_valid
#print axioms terminal
#print axioms sweep_eq
#print axioms sweep_le
end RouteDigits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
