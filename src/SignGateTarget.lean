import SignGateCode
import Alias29Query
import Alias29HotFrame
import Alias29Map
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (unpackWord)
open Uniform2752.Digest (Mark good)
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 950000
open Alias29.Images
open Alias29.U2754.Digest (limbs chunks base p)
open DigestGate (v z combine)
def lookCode := targetCode.take 5
def lastCode := targetCode.drop 6
shrincs_block look := symRun {} lookCode 0x12fc#64 5
shrincs_block lastPart := symRun {} lastCode 0x1314#64 17
end Alias29.U2752.Signer.Scan
