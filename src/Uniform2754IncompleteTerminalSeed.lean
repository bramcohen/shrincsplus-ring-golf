import Uniform2754IncompleteTerminalWeighted
import Uniform2754IncompleteTerminalProduct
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
namespace Terminal
open _root_.Uniform2754.IncompleteEndFold (lin guardSeed billOf)
variable {H : Type} {m r : ℕ}

def scale (p : ℚ≥0 × ℚ≥0) (m r : ℕ) : ℚ :=
  (p.1 : ℚ)^(m-r) * (p.2 : ℚ)^r

theorem scaleLin (p : ℚ≥0 × ℚ≥0) (le : r ≤ m) :
    (m.factorial : ℚ) * scale p m r =
      r.factorial * ((m-r).factorial : ℚ) * (lin 1 p m m r : ℚ) := by
  rw [←GuardTile.chooseFact le,lin,if_pos rfl]
  unfold scale
  push_cast
  ring

theorem seedSum (S : Finset H) (p : ℚ≥0 × ℚ≥0) (small : m ≤ 4) (le : r ≤ m) :
    (∑ d ∈ range (min S.card (4-m)+1), ∑ _ ∈ S.powersetCard d,
      (m.factorial : ℚ) * (_root_.Uniform2754.IncompleteRows.fee d m : ℚ) * scale p m r) =
      r.factorial * ((m-r).factorial : ℚ) *
        (guardSeed (billOf _root_.Uniform2754.IncompleteRows.fee) p ⟨S.card,m,r⟩ : ℚ) := by
  rw [Partial.IncompleteGuard.guardPrice S m r p small]
  simp only [NNRat.cast_sum,NNRat.cast_mul,mul_sum]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro _ _
  rw [mul_right_comm,scaleLin p le]
  ring

#print axioms seedSum
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
