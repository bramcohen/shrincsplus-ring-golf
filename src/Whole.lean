import Match_CodeWBase
import Mathlib.Tactic.Linarith
open ShrincsGolfCandidate.CodeW
namespace Whole2049
attribute [local instance 10] Classical.propDecidable
def bit (t : Choice) (r d : ℕ) := t.leaf r / 2^(roundL r - (d+1)) % 2
end Whole2049
