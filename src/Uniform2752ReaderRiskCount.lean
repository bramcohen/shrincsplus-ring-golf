import Uniform2752PlayerPathReal

/-! Index all comparisons at one packed place, including the zero
labels. Sector 0 and 1 are the two half sites. The other four sectors
are the quarter sites, in side order. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.MenuRisk
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
set_option exponentiation.threshold 2000

inductive Width where
  | w16 | w32 | w64

namespace Width

def owners : Width → ℕ
  | .w16 => 16
  | .w32 => 32
  | .w64 => 64

def length (w : Width) (s : Fin 6) : ℕ :=
  match w with
  | .w16 => if s.val < 2 then 25 else 5
  | .w32 => if s.val < 2 then 17 else if s.val % 2 = 0 then 5 else 4
  | .w64 => if s.val < 2 then 15 else 4

def budget : Width → ℕ
  | .w16 => 81920
  | .w32 => 77824
  | .w64 => 119808

abbrev Pair (n : ℕ) := Σ j : Fin n, Fin j.val

abbrev Test (w : Width) :=
  Fin w.owners × (Σ s : Fin 6, Pair (w.length s)) × Fin 8

theorem tests (w : Width) : Fintype.card w.Test = w.budget := by
  simp only [Test, Pair, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin]
  cases w <;> decide +kernel

theorem budget_le (w : Width) : w.budget ≤ 119808 := by
  cases w <;> decide +kernel

/-- Position zero corresponds to degree seven. All quarter stages
precede the half stages. -/
def stage {w : Width} (t : w.Test) : ℕ :=
  (if t.2.1.1.val < 2 then 8 else 0) + t.2.2.val

theorem lower_degree {w : Width} (p : Fin w.owners)
    (s : Fin 6) (ij : Pair (w.length s)) (i j : Fin 8) (lt : i < j) :
    stage (w := w) (p,⟨s,ij⟩,i) < stage (w := w) (p,⟨s,ij⟩,j) := by
  exact Nat.add_lt_add_left lt _

theorem quarter_first {w : Width} (a b : w.Test)
    (ha : 2 ≤ a.2.1.1.val) (hb : b.2.1.1.val < 2) : stage a < stage b := by
  rw [stage, stage, if_neg (not_lt.mpr ha), if_pos hb]
  omega

end Width
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.MenuRisk
