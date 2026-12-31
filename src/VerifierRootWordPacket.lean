import VerifierOwnerRoute
namespace Alias29.U2752.Verifier.RootWords
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Accepted)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000
open ShrincsGolfCandidate.S2795.Wire (mkQuery unpackWord query_word packWords packWords_toNat)
open Uniform2754.Calls.Wire (hi lo)
open RingSibling (ofField)
abbrev Payload := Uniform2754.Calls.Wire.Root
end Alias29.U2752.Verifier.RootWords
