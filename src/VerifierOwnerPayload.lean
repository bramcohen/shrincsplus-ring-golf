import VerifierOwnerPacket
import Uniform2754CallsAddress
namespace Alias29.U2752.Verifier.OwnerRoot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Forward (part pc run)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 340000
open RingSibling (ofField)
open Uniform2754.Calls.Wire (Root hi)
def index (r : Root) := BitVec.ofNat 64 (r.p.val + r.owner.val * 2^48)
def request (r : Root) := packet (index r) (ofField r.x.val) (ofField r.y.val)
structure Matches (s : MachineState) (r : Root) : Prop where
 position : s.getMem 4320 = BitVec.ofNat 64 r.p.val
 owner : s.getMem 4368 = BitVec.ofNat 64 r.owner.val
 left : RingSibling.node s = ofField r.x.val
 right : RingSibling.peer s = ofField r.y.val
theorem Matches.eq {s : MachineState} {r : Root} (m : Matches s r) :
  query s = request r := by
 rw [query, m.left, m.right, address, m.position, m.owner,
  bv_or_shift_eq_add r.p.isLt (by decide) (by omega)]
 rfl
end Alias29.U2752.Verifier.OwnerRoot
