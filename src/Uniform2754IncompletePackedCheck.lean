import Uniform2754IncompleteSpec
import Alias29Alphabet

namespace Uniform2754.IncompleteLaw
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 50000

def packedTuple (a i : ℕ) : Word :=
  let v := _root_.Alias29.Alphabet.word a i
  (_root_.Alias29.Alphabet.digit v 0,_root_.Alias29.Alphabet.digit v 1,
    _root_.Alias29.Alphabet.digit v 2,_root_.Alias29.Alphabet.digit v 3)

theorem middlePacked : ∀ k < 375, ∀ j < uniformWt 1445 375 k,
    packedTuple _root_.Alias29.Alphabet.middle (k*1445/375+j) = spec28.word k := by
  decide +kernel

theorem lastPacked : ∀ k < 315, ∀ j < uniformWt 2025 315 k,
    packedTuple _root_.Alias29.Alphabet.last (k*2025/315+j) = spec32.word k := by
  decide +kernel

#print axioms middlePacked
#print axioms lastPacked
end Uniform2754.IncompleteLaw
