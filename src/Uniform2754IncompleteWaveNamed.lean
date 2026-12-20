import Uniform2754IncompleteWaveTransition
import Uniform2754IncompleteWaveBlock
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

abbrev NameFee (n : ℕ) :=
  Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → ℕ → ℚ≥0

def namedSum (S U : Finset (Fin n)) (a : ℕ) (v : Mon) (x : ℕ) (P : NameFee n) :=
  ∑ E ∈ S.powersetCard v.e, ∑ F ∈ U.powersetCard (v.j-v.e),
    ∑ X ∈ (U \ F).powersetCard x, ∑ i ∈ range (a+1), P E F X i

def limitFee (D : WordBlock) (G : Group) (T : Vec Cut ℚ≥0)
    (a k : ℕ) (good : Bool) (m : ℕ) (v : Mon) (x y i : ℕ) : ℚ≥0 :=
  ((a-k).factorial * (v.e.factorial : ℚ≥0) * (v.j-v.e).factorial * x.factorial * y.factorial) *
    (D.word good m k (a-k) i * withReturns D G T a v.l i x y * v.w)

theorem namedLe (D : WordBlock) (G : Group) (T : Vec Cut ℚ≥0)
    (s : Cut) (S U : Finset (Fin n)) (hs : S.card = s.a) (hu : U.card = s.u)
    (a : ℕ) (good : Bool) (m : ℕ) (v : Mon) (x y : ℕ)
    (eq : _root_.Uniform2754.IncompleteBlockFold.target D s.k a v x y 0 = s)
    (P : NameFee n)
    (le : ∀ E ∈ S.powersetCard v.e, ∀ F ∈ U.powersetCard (v.j-v.e),
      ∀ X ∈ (U \ F).powersetCard x, ∀ i ∈ range (a+1),
        P E F X i ≤ limitFee D G T a s.k good m v x y i) :
    namedSum S U a v x P ≤ orders s *
      ((∑ i ∈ range (a+1), D.word good m s.k (a-s.k) i * withReturns D G T a v.l i x y) * v.w) := by
  have ha := congrArg Cut.a eq.symm
  have hU := congrArg Cut.u eq.symm
  have hC := congrArg Cut.c eq.symm
  simp only [_root_.Uniform2754.IncompleteBlockFold.target] at ha hU hC
  apply partitionSum s S U hs hu (a-s.k) (v.j-v.e) v.e x y ha (by omega)
  · cases h : D.merge <;> simp [h] at hU hC <;> simp [hU,hC]
    congr 1
    omega
  intro E hE F hF X hX
  rw [sum_mul,mul_sum]
  exact sum_le_sum (le E hE F hF X hX)

#print axioms namedLe
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
