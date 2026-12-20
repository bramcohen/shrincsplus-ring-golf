import Uniform2754IncompleteWaveEndpoint
import Uniform2754IncompleteWaveQuiet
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
variable {inner : Bool} {i : ℕ} {a : Fin n}

theorem ageWidth (hi : i ≤ 4) (time : horizon inner h)
    (age : ∀ j x, present f p t inner h j x a → 10 ≤ i+j) :
    widthAt h (levelOf f p t inner h a) ≤ stretch h * 2^i := by
  have low : 10-i ≤ levelOf f p t inner h a := by
    unfold levelOf
    split
    next u =>
      have e := age _ _ u.choose_spec
      have b : inner.toNat ≤ 1 := by cases inner <;> decide
      unfold tier
      split_ifs <;> omega
    unfold horizon at time
    omega
  have eq : widthAt h (10-i) = stretch h * 2^i := by
    unfold widthAt stretch
    split <;> interval_cases i <;> norm_num
  rw [←eq]
  exact Nat.div_le_div_left (Nat.pow_le_pow_right (by decide : 0 < 2) low) (by positivity)

#print axioms ageWidth
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
