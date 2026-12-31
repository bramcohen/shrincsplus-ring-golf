import Close
import Whole
import Alt131
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs
namespace Placement.Decode
open ShrincsGolfCandidate.CodeW Finset Alt131
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
abbrev Words := Fin 15 → Fin 255
abbrev Packet := Fin (2^52) × Fin (255^15)
structure Config (U n r D : ℕ) : Prop where
 owner : D * U = 64
 path : n * (2^r * (4 * 8)) = 2^46
 active : (U=16 ∧ n=128 ∧ r=34) ∨ (U=32 ∧ n=64 ∧ r=35)
variable {U n r D : ℕ}
end Placement.Decode
