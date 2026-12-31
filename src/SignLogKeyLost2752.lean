import SignLogKeyRecovery2752
import Top2752KeygenTie
import Uniform2752TopKey

/-! Common-coordinate predicate for the actual missing-root event. -/
namespace Alias29.U2752.KeygenTie
open ShrincsGolf
open Uniform2752.KeyTreeSep (QAll KeyWord qall_map qall_root_layer)
set_option autoImplicit false
set_option maxRecDepth 8000

theorem lost_words (sk : SecretKey) : QAll KeyWord (plan.lost sk) := by
  rw [Keygen.Plan.lost, model]
  exact qall_map _ _ _ (qall_map _ _ _ (qall_root_layer Top.scanFull sk Top.word_scan))

#print axioms lost_words
end Alias29.U2752.KeygenTie
