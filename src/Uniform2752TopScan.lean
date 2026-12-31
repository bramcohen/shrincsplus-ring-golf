import Alias29PortNumbers
import Alias29PortNode
import Uniform2752CapCheck
import Alias29PortAll
namespace Uniform2752.Top
open Finset BigOperators ShrincsGolfCandidate.Match
set_option autoImplicit false
structure Row where
 modulus : ℕ
 child : ℕ
 target : ℕ
def row (j : ℕ) : Row :=
 if j < 2 then ⟨524288, 7183, 1⟩
 else if j < 4 then ⟨256, 1492, 7183⟩
 else if j < 8 then ⟨128, 543, 1492⟩
 else if j < 16 then ⟨56, 263, 543⟩
 else if j < 32 then ⟨32, 180, 263⟩
 else if j < 64 then ⟨16, 144, 180⟩
 else if j < 103 then ⟨16, 140, 144⟩
 else if j < 128 then ⟨1, 14, 144⟩
 else if j < 206 then ⟨1, 13, 140⟩
 else if j < 256 then ⟨1, 5, 14⟩
 else ⟨1, 5, 13⟩
def cap (j : ℕ) := if j < 412 then (row j).target else 5
abbrev Site := Fin 411
variable {Ω : Type} {i : Site}
variable [Fintype Ω]
end Uniform2752.Top
