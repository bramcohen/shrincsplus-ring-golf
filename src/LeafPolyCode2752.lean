import KeygenImage2752
import SignImage2752
import Alias29StartBase

/-! The two placements of the HT3 coefficient and polynomial loops.
The JAL offsets and the signer's two mark pointers differ. -/

namespace Alias29.U2752.LeafPoly
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

def image (sign : Bool) := if sign then Signer.image else Keygen.Image2752.image
def coefficient (sign : Bool) : Word := if sign then 24252 else 6140
def leaf (sign : Bool) : Word := if sign then 24316 else 6204
def chain (sign : Bool) : Word := if sign then 24356 else 6212
def mark (sign : Bool) : Word := if sign then 24468 else 6324
def maddPC (sign : Bool) : Word := if sign then 24932 else 6768

def coefCode (sign : Bool) : List (BitVec 32) := [
  0x00000693, 0x00000713, 0x00000793, 0x00060e13, 0xffce0e13, 0x000e6803,
  if sign then 0x29000fef else 0x25c00fef, 0x019e2023, 0xffde18e3,
  0x00d43023, 0x00e43423, 0x00f43823, 0x01840413, 0xffff0f13, 0xfc0f14e3, 0x04050613]

def leafCode (sign : Bool) : List (BitVec 32) :=
  (if sign then [0x3b100313, 0x02430333, 0x00431c13, 0x00231313,
    0x00830a37, 0x014c0c33, 0x00e40a37, 0x01430333] else []) ++ [0x00000493, 0x00006e37]

def chainCode (sign : Bool) : List (BitVec 32) := [
  0x01600993, 0x03b989b3, 0x009989b3, 0x00198993, 0x00000693, 0x00000713,
  0x00000793, 0x00005eb7, 0x00040f13, 0xfe8f0f13, 0x000f3803, 0x008f3883,
  0x010f3903, if sign then 0x20c00fef else 0x1f800fef, 0xffdf16e3,
  0x01021f13, 0x00003a37, 0x014f6f33, 0x01c49a13, 0x014f6f33, 0x00000e93,
  0x02a00b93, 0x0014ba13, 0x414b8bb3, 0x02053023, 0x02053423, 0x02053823, 0x02053c23]

def maddCode : List (BitVec 32) := [
  0x0336ba33, 0x033686b3, 0x010686b3, 0x0106bab3, 0x015a0a33, 0x033787b3,
  0x03373ab3, 0x015787b3, 0x012787b3, 0x03370733, 0x01170733, 0x01173ab3,
  0x015787b3, 0x01470733, 0x01473ab3, 0x015787b3, 0x00779793, 0x03975a13,
  0x0147e7b3, 0x03a7dcb3, 0x03a7f7b3, 0x00771713, 0x00775713, 0x005c9a13,
  0x019a0a33, 0x014686b3, 0x0146bab3, 0x01570733, 0x02168a13, 0x00da3ab3,
  0x01570ab3, 0x039adb13, 0x00fb0b33, 0x01ab6e63, 0x001c8c93, 0x000a0693,
  0x007a9713, 0x00775713, 0x00000793, 0x000f8067, 0x03975a93, 0x03979a13,
  0x01470733, 0x015787b3, 0x0077d793, 0x000f8067]

private theorem loops_at (sign : Bool) : CodeAt (image sign) (coefficient sign)
    (coefCode sign ++ leafCode sign ++ chainCode sign) := by
  cases sign <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem coef_at (sign : Bool) : CodeAt (image sign) (coefficient sign) (coefCode sign) := by
  cases sign <;> exact CodeAt.sub (loops_at _) 0 16 (by decide)

theorem leaf_at (sign : Bool) : CodeAt (image sign) (leaf sign) (leafCode sign) := by
  cases sign
  · exact CodeAt.sub (loops_at false) 16 2 (by decide)
  · exact CodeAt.sub (loops_at true) 16 10 (by decide)

theorem chain_at (sign : Bool) : CodeAt (image sign) (chain sign) (chainCode sign) := by
  cases sign
  · exact CodeAt.sub (loops_at false) 18 28 (by decide)
  · exact CodeAt.sub (loops_at true) 26 28 (by decide)

theorem madd_at (sign : Bool) : CodeAt (image sign) (maddPC sign) maddCode := by
  cases sign <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

#print axioms coef_at
#print axioms leaf_at
#print axioms chain_at
#print axioms madd_at
end Alias29.U2752.LeafPoly

-- rss41002
