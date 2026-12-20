import Uniform2754IncompleteTerminalWordFee
import Uniform2754IncompleteTerminalWordSets
import Uniform2754IncompleteTerminalMissed
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
namespace Terminal
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {k : Fin 3} {B : ℕ} {r : Ticket} {b : Bucket n} {s : Finset (Fin n)}
open Partial.EndWord (tableMask)

def active (s : Finset (Fin n)) (x : Fin n → Choice) := s.filter fun i => (x i).1 ≠ .dark

theorem fullBit {i : ℕ} (h : i < 4) : (15:ℕ).testBit i = true := by
  interval_cases i <;> decide

theorem activeFailure {w M : ℕ} {x : Fin n → Choice} (lo : B ≤ 4*w) (hw : w < 11)
    (runs : ∀ i ∈ s, Models (Event.path k (b i)) (Event.path k r) (4*w) (x i).1)
    (cm : ∀ i ∈ s, (x i).2 = physicalMask w r (b i))
    (state : maskState (active s x) x M) : failureAt B k r b s (4*w) M := by
  intro j hj
  rw [state, and_iff_right (fullBit hj),
    commonFailure lo hw hj (fun i => (x i.val).1) (fun i => runs i.val i.property)]
  constructor
  · intro all i
    by_cases d : (x i.val).1 = .dark
    · rw [d]
      exact fullBit hj
    rw [←cm i.val i.property]
    exact all _ (mem_filter.mpr ⟨i.property,d⟩)
  intro all i hi
  have m := (mem_filter.mp hi).1
  rw [cm _ m]
  exact all ⟨i,m⟩

theorem existsMask (s : Finset (Fin n)) (x : Fin n → Choice) :
    ∃ M < 16, maskState s x M := by
  let f := fun j => decide (∀ i ∈ s, (tableMask (x i).1 (x i).2).testBit j = true)
  have small : encode f < 16 := by
    simp only [encode,sum_range_succ,sum_range_zero]
    split_ifs <;> decide
  refine ⟨encode f,small,?_⟩
  intro j
  by_cases hj : j < 4
  · rw [encodeBit f hj,and_iff_right (fullBit hj)]
    exact decide_eq_true_iff
  have a : 16 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ j by omega)
  rw [Nat.testBit_eq_false_of_lt (small.trans_le a),
    Nat.testBit_eq_false_of_lt (show 15 < 2^j by omega)]
  simp

#print axioms activeFailure
#print axioms existsMask
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
