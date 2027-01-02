import VerifierOwnerPacket
import Uniform2754CallsAddress

/-! Identify the kind-5 owner header and address words.
This specialization uses two 129-bit input labels,
a 48-bit position and a six-bit owner. -/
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

private theorem bits (a b : Fin 2) :
    (((BitVec.ofNat 64 b.val <<< (1 : Nat)) ||| BitVec.ofNat 64 a.val)
      <<< (40 : Nat) ||| 1280).toNat = 5*2^8 + a.val*2^40 + b.val*2^41 := by
  revert a b
  decide +kernel

/-- The other header fields, including the nonce, are zero apart
from kind 5 and the two label bits in positions 40 and 41. -/
theorem header_value (r : Root) :
    (header (ofField r.x.val) (ofField r.y.val)).toNat =
      5*2^8 + (hi r.x).val*2^40 + (hi r.y).val*2^41 :=
  bits (hi r.x) (hi r.y)

theorem index_value (r : Root) : (index r).toNat = r.p.val + r.owner.val*2^48 := by
  rw [index,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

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

theorem Request.typed {s t : MachineState} {r : Root} (a : Request s t) (m : Matches s r) :
    hashInput t = request r := a.exact.trans m.eq

end Alias29.U2752.Verifier.OwnerRoot
