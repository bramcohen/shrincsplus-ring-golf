import Uniform2754IncompleteWaveMass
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
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open _root_.Uniform2754.IncompleteBlockFold
open _root_.Uniform2754.BlockFold (Vec)

def reuse (y L : ℕ) : ℚ≥0 := ((y+L).descFactorial L : ℚ≥0)

theorem reuseEq (y L : ℕ) :
    reuse y L = ((L.factorial * (y+L).choose L : ℕ) : ℚ≥0) := by
  rw [reuse,Nat.descFactorial_eq_factorial_mul_choose]

theorem reuseFact (y L : ℕ) :
    reuse y L * y.factorial = ((y+L).factorial : ℚ≥0) := by
  rw [reuseEq,←Nat.cast_mul]
  exact congrArg Nat.cast (by rw [mul_comm L.factorial,←Nat.choose_mul_factorial_mul_factorial
    (show L ≤ y+L by omega),Nat.add_sub_cancel])

/-- Keep only the transition that draws every reused label from the
second class. The two older classes have zero occupancy at the next cut. -/
def takeLater (D : _root_.Uniform2754.IncompleteBlockFold.Block) (g : Group) (T : Vec Cut ℚ≥0) (i L x y : ℕ) :=
  if g.lo ≤ y+L ∧ y+L ≤ g.hi ∧ i+x+y+L ≤ D.cap then
    T ⟨i,x,y+L,0,0⟩ * reuse y L else 0

theorem takeLaterLe (D : _root_.Uniform2754.IncompleteBlockFold.Block) (g : Group) (T : Vec Cut ℚ≥0) (i L x y : ℕ) :
    takeLater D g T i L x y ≤ contract D g T i L x y 0 := by
  simp only [takeLater,contract,Nat.add_zero]
  split
  · refine le_trans ?_ (single_le_sum (fun _ _ => zero_le) (mem_range.mpr (Nat.lt_succ_self L)))
    simp [phi,reuseEq]
  exact le_rfl

def withReturns (D : _root_.Uniform2754.IncompleteBlockFold.Block) (g : Group) (T : Vec Cut ℚ≥0) (a l i x y : ℕ) :=
  ∑ r ∈ range (min (a-i) (g.hi-l) + 1),
    takeLater D g T i (l+r) x y * ((a-i).choose r * D.ret ^ r)

theorem withReturnsLe (D : _root_.Uniform2754.IncompleteBlockFold.Block) (g : Group) (T : Vec Cut ℚ≥0) (a l i x y : ℕ) :
    withReturns D g T a l i x y ≤ _root_.Uniform2754.IncompleteBlockFold.returns D g T a l i x y 0 := by
  exact sum_le_sum fun _ _ => mul_le_mul' (takeLaterLe _ _ _ _ _ _ _) le_rfl

#print axioms reuseFact
#print axioms withReturnsLe
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
