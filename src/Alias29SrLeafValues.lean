import Alias29TreeTerms
import Alias29TreeLeafModel
namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Scheme
open FieldTree
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 140000

def coefficients (sk : SecretKey) (h : Hash) (i : Nat) :=
  evalWithAnswerFn h (coefsM (seed128 sk) 3 0 (i/12))

def topLeaf (sk : SecretKey) (h : Hash) (i : Nat) :=
  (evalWithAnswerFn h (htLeafM 3 0 i (coefficients sk h i) [])).1

def topLeaves (sk : SecretKey) (h : Hash) := (List.range 412).map (topLeaf sk h)

end
end Alias29.Images.Tree
