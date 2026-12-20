import Uniform2754IncompleteTerminalTwoHeads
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
local instance : DecidableEq Role := Classical.typeDecidableEq _

def extensions (a : Role) (l : ℕ) (tail : Option (List Bool)) :=
  match tail with
  | none => (words l).image (appendBits a)
  | some bits => {appendBits a bits}

def tailPrice : Option (List Bool) → ℚ
  | none => 1
  | some bits => 1 / 2^bits.length

theorem exFee (p : ℕ → ℚ≥0 × ℚ≥0) (tag : Bool) (a : Role) (bits : List Bool) :
    unitFee p tag (appendBits a bits) = unitFee p tag a * (1 / 2^bits.length) := by
  simp only [unitFee,appendBits,List.length_append,pow_add]
  ring

theorem exSum (p : ℕ → ℚ≥0 × ℚ≥0) (tag : Bool) (a : Role) (l : ℕ)
    (tail : Option (List Bool)) :
    ∑ v ∈ extensions a l tail, unitFee p tag v ≤ unitFee p tag a * tailPrice tail := by
  cases tail with
  | some bits => simp [extensions,exFee,tailPrice]
  | none =>
    have inj : Function.Injective (appendBits a) := by
      intro x y h
      exact List.append_cancel_left (congrArg Role.bits h)
    rw [extensions,sum_image inj.injOn,tailPrice]
    simp only [exFee,←mul_sum]
    exact mul_le_mul_of_nonneg_left (wordsSum l) (by unfold unitFee; split <;> positivity)

theorem exMem (a : Role) (x : Ticket) (w : ℕ) (u : Run) :
    appendBits a (suffixBits w u x) ∈ extensions a (46-endPos w u) none :=
  mem_image_of_mem _ (wordsMem (readBitsOk x _ _).1)

#print axioms exSum
#print axioms exMem
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
