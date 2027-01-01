import ReaderInstalledPacket2752
import Uniform2752ReaderPhysicalHeader

/-! See ReaderInstalledProducer2752 §32. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open _root_.Alias29.U2752.Verifier
open Uniform2752.Digest (Accepted)
open Uniform2754.Calls.Wire (Position widen)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

def deepPosition (A : Accepted) : Position :=
  widen (Physical.packed (RingDigits.positions A))

theorem deepHeader (A : Accepted) :
    (Unpack.tag A).toNat = 231 + (deepPosition A).val * 2^8 := by
  let p := RingDigits.positions A
  let a := BitVec.ofNat 64 p.1.val
  let b := BitVec.ofNat 64 p.2.1.val
  let c := BitVec.ofNat 64 p.2.2.1.val
  let d := BitVec.ofNat 64 p.2.2.2.val
  let ab := a ||| (b <<< (9 : ℕ))
  let abc := ab ||| (c <<< (19 : ℕ))
  let abcd := abc ||| (d <<< (28 : ℕ))
  have aa : a.toNat = p.1.val := by rw [a,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have bb : b.toNat = p.2.1.val := by rw [b,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have cc : c.toNat = p.2.2.1.val := by rw [c,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have dd : d.toNat = p.2.2.2.val := by rw [d,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have e1 : ab.toNat = p.1.val + p.2.1.val * 2^9 := by
    unfold ab
    rw [joinAt a b 9 (by decide) (by omega),aa,bb,Nat.mod_eq_of_lt (by omega)]
  have e2 : abc.toNat = ab.toNat + p.2.2.1.val * 2^19 := by
    unfold abc
    rw [joinAt ab c 19 (by decide) (by omega),cc,Nat.mod_eq_of_lt (by omega)]
  have e3 : abcd.toNat = abc.toNat + p.2.2.2.val * 2^28 := by
    unfold abcd
    rw [joinAt abc d 28 (by decide) (by omega),dd,Nat.mod_eq_of_lt (by omega)]
  have packed : (deepPosition A).val = abcd.toNat := by
    change (Physical.packed p).val = _
    simp only [Physical.packed]
    omega
  change ((abcd <<< (8 : ℕ)) ||| 231#64).toNat = _
  rw [BitVec.or_comm,joinAt 231 abcd 8 (by decide) (by decide),
    show (231#64).toNat = 231 by rfl,Nat.mod_eq_of_lt (by omega),packed]

#print axioms deepHeader
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
