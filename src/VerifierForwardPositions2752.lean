import VerifierForwardInputs
import VerifierGuardCall
import Uniform2754CallsAddress
namespace Alias29.U2752.Verifier.Forward
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1100000
open Uniform2752.Digest (Accepted)
def address (row site degree : Nat) := row * 2^26 + site * 2^14 + (degree+1) * 2^8
variable {a : Accepted} {s t : MachineState} {w : Word}
private theorem serial_word (x : BitVec 16) :
  ((45#64 <<< (26 : Nat)) + (x.zeroExtend 64 <<< (14 : Nat)) + 256).toNat =
   address 45 x.toNat 0 := by
 have := x.isLt
 simp only [address, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
  BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.shiftLeft_eq,
  show (256 : Word).toNat = 256 from rfl]
 omega
private theorem add_degree {base d : Word} {c : Nat} (b : base.toNat = address 45 c 0)
  (hc : c < 2049) (hd : d.toNat ≤ 22) (k : Nat) (hk : k ≤ 13) :
  (base + ((d + BitVec.ofNat 64 k) <<< (8 : Nat))).toNat =
   address 45 c (d.toNat+k) := by
 rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
  BitVec.toNat_add, BitVec.toNat_ofNat, b]
 unfold address
 omega
theorem Inputs.serial_nat (p : Inputs s a) :
  (serial s).toNat = address 45 (column (seed a) (route a) 46) 0 := by
 have r := (item_read p.bounded 45).1.own
 rw [p.owner, p.path] at r
 rw [serial, serial_word, r]
theorem Inputs.first_serial (p : Inputs s a) :
  (firstSerial s).toNat = address 45 (column (seed a) (route a) 46) (value a 46 + 12) := by
 have site := column_lt ((seed_small a).trans (by decide : 64 < 2049)) (route a) 46
 have small := p.last.1.trans_le p.last.2.1
 have r := add_degree p.serial_nat site small 12 (by decide)
 rw [p.last.1] at r
 exact r
#print axioms Inputs.serial_nat
#print axioms Inputs.first_serial
end Alias29.U2752.Verifier.Forward
