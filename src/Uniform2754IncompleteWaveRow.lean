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
open _root_.Uniform2754.IncompleteSlots (Weight row)

def unitReturn (w : Weight) : ℚ≥0 := (w.r : ℚ≥0) / 2048

theorem rowFactor (w : Weight) {l m : ℕ} (le : l ≤ m) :
    (m.factorial : ℚ≥0) * row w m m l (if w.e then m else 0) =
      (m.choose l : ℚ≥0) * (w.n:ℚ≥0)^(m-l) * unitReturn w ^ l := by
  rw [row,if_pos ⟨rfl,le,rfl⟩,←Nat.choose_mul_factorial_mul_factorial le,unitReturn]
  push_cast
  rw [pow_mul,show (2:ℚ≥0)^11 = 2048 by norm_num]
  rw [div_pow]
  field_simp

theorem rowSubset (w : Weight) (M : Finset (Fin n)) {l : ℕ} (le : l ≤ M.card) :
    (∑ T ∈ M.powersetCard l, (w.n:ℚ≥0)^(M.card-T.card) * unitReturn w ^ T.card) =
      (M.card.factorial : ℚ≥0) * row w M.card M.card l (if w.e then M.card else 0) := by
  rw [rowFactor w le]
  have eq (T : Finset (Fin n)) (m : T ∈ M.powersetCard l) :
      (w.n:ℚ≥0)^(M.card-T.card) * unitReturn w ^ T.card =
        (w.n:ℚ≥0)^(M.card-l) * unitReturn w ^ l := by
    rw [(mem_powersetCard.mp m).2]
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,card_powersetCard,mul_assoc]

#print axioms rowSubset
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
