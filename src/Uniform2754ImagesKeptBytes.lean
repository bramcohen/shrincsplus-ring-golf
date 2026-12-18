import Uniform2754ImagesArray
import Alias29ColumnContest
namespace Alias29.U2754.Images.Kept
open ShrincsGolf OracleComp OracleSpec Alias29.Contest
open Alias29.U2754.Images.Format (Sig)
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000
set_option exponentiation.threshold 24000

def size : Sizes := ⟨2754⟩
theorem legal : size.Valid := by decide +kernel
abbrev Buffer := ShrincsGolf.Bytes size.signature
open Alias29.U2754.Images.Format (Codec)
private theorem radix (n : ℕ) : (List.replicate n 256).prod = 2^(8*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.prod_cons,ih,Nat.mul_succ,Nat.pow_add,Nat.mul_comm]
theorem width : Format.octets.prod = 2^(8*size.signature) := radix 2754
attribute [local irreducible] Format.octets Format.fields Format.arrayCode
def bits : Codec (Fin Format.octets.prod) Buffer where
  put x := BitVec.ofFin (Fin.cast width x)
  get y := Fin.cast width.symm y.toFin
  read x := by apply Fin.ext; rfl
  write y := by apply BitVec.eq_of_toNat_eq; rfl
def octetWire := Format.arrayCode.thenDo ((Format.number Format.octets).thenDo bits)
def pack (s : Sig) : Buffer := octetWire.put (Format.emit s)
def unpack (b : Buffer) := Format.readBytes (octetWire.get b)
attribute [local irreducible] octetWire
theorem canonical (b : Buffer) (s : Sig) : unpack b = some s ↔ pack s = b := by
  rw [unpack,Format.onlyBytes,pack]
  constructor
  · intro h; rw [h,octetWire.write]
  · intro h; rw [←h,octetWire.read]
theorem recover (s : Sig) : unpack (pack s) = some s := (canonical _ _).mpr rfl
#print axioms canonical

end Alias29.U2754.Images.Kept

