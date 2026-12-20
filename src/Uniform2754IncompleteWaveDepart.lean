import Uniform2754IncompleteWaveChain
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
abbrev WordBlock := _root_.Uniform2754.IncompleteBlockFold.Block

def nextMass (D : WordBlock) (g : Group) (T : Vec Cut ℚ≥0) (i L x y : ℕ) : ℚ≥0 :=
  if g.lo ≤ y+L ∧ y+L ≤ g.hi ∧ i+x+y+L ≤ D.cap then
    T ⟨i,x,y+L,0,0⟩ * (y+L).factorial else 0

theorem nextMassEq (D : WordBlock) (g : Group) (T : Vec Cut ℚ≥0) (i L x y : ℕ) :
    nextMass D g T i L x y = y.factorial * takeLater D g T i L x y := by
  unfold nextMass takeLater
  split
  · rw [←reuseFact]
    ring
  rw [mul_zero]

theorem departSum (D : WordBlock) (g : Group) (T : Vec Cut ℚ≥0) (a l i x y : ℕ)
    (E : Finset (Fin n)) (size : E.card = a-i) :
    (∑ R ∈ E.powerset, nextMass D g T i (l+R.card) x y * D.ret^R.card) =
      y.factorial * withReturns D g T a l i x y := by
  rw [sum_powerset_apply_card (fun r => nextMass D g T i (l+r) x y * D.ret^r),size,
    withReturns,mul_sum]
  let A := range (min (a-i) (g.hi-l)+1)
  have sub : A ⊆ range (a-i+1) := range_subset_range.mpr (by omega)
  rw [←sum_subset sub]
  · apply sum_congr rfl
    intro r _
    rw [nsmul_eq_mul,nextMassEq]
    ring
  intro r m out
  simp only [mem_range,A] at m out
  have bad : ¬ (g.lo ≤ y+(l+r) ∧ y+(l+r) ≤ g.hi ∧ i+x+y+(l+r) ≤ D.cap) := by omega
  simp [nextMass,bad]

#print axioms departSum
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
