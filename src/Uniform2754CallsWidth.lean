import Uniform2754CallsTrace
import Uniform2754DrawLayout

/-! The owner width at a place, independent of the frame census. -/
namespace Uniform2754.Calls.Digest
open Alias29 (rawMass)
open Alias29.U2754.Digest (Place)
noncomputable section

def tier (m : ℕ) : Width := if m = 745 then .w16 else if m = 820 then .w32 else .w64
def width (s : Place) := tier (rawMass s)

end
end Uniform2754.Calls.Digest
