import Alias29Query
import Mathlib.Data.ZMod.Basic

/-! The tag-3 message query shared by the signing loop and
Alias29ColumnMessage. The salt is written with its underlying type. -/

namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf RiscvZkvm.Rv64 ShrincsGolfCandidate.S2795.Wire
noncomputable section

def words (r : ZMod (2^92)) (m : Message) : Nat → Word
  | 0 => 3
  | 1 => BitVec.ofNat 64 r.val
  | 2 => BitVec.ofNat 64 (r.val/2^64)
  | 3 => m.extractLsb' 0 64
  | 4 => m.extractLsb' 64 64
  | 5 => m.extractLsb' 128 64
  | 6 => m.extractLsb' 192 64
  | _ => 0
def msg (r : ZMod (2^92)) (m : Message) := mkQuery 1 (by decide) (words r m)

end
end Short2755.Primary.RootGame.Alias29.External.Projection
