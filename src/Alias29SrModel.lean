import Alias29SrSpec
import Alias29PortAll
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
namespace Alias29.Images.FieldTree.Sr
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Dp
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.Match (disc)
def asked {α : Type} (h : Hash) (p : OracleComp HashSpec α) : List Query :=
 OracleComp.construct (fun _ => []) (fun q _ next => q :: next (h q)) p
@[simp] theorem asked_pure (h : Hash) {α : Type} (a : α) : asked h (pure a : OracleComp HashSpec α) = [] := rfl
@[simp] theorem asked_hQuery (h : Hash) (q : Query) : asked h (hQuery q) = [q] := rfl
end Alias29.Images.FieldTree.Sr
namespace Alias29.Images.FieldTree.Sr.Signer
open ShrincsGolf OracleComp OracleSpec
open Alias29.Images.FieldTree.Sr
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open Alias29.Images.FieldTree.Sr (asked asked_pure asked_hQuery)
open ShrincsGolfCandidate.Match (disc newp tauH)
section
variable (h : Hash) (c : Ctx)
end
end Alias29.Images.FieldTree.Sr.Signer
