import Uniform2754IncompleteD1PackedCore
import Uniform2754IncompleteD1JumpState
import Uniform2754IncompleteD1JumpUnits
import Uniform2754IncompleteD1JumpTable

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide.Thinning (mass)
set_option Elab.async false

def seedMass (r : Row) (c i : ℕ) :=
  mass r.lanes (jumpUnits r.lanes (jumpPaidWord jumpTable r.width r.lanes c)) i

def seedEntry (r : Row) (c i : ℕ) : List PackedRow :=
  let x := seedMass r c i
  if x = 0 then [] else [⟨jumpOut r c i,0,x⟩]

def seedRows (r : Row) :=
  (List.range (r.lanes+1)).flatMap fun c =>
    (List.range (r.lanes+1)).flatMap (seedEntry r c)

#print axioms seedRows
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
