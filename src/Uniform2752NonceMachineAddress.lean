import Uniform2752NonceFillPath

/-! Identify the eight machine words with the exact ring query. See NonceCount2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000


open ShrincsGolf _root_.Alias29.U2754.Images
open Uniform2752.Reader.PM
open Uniform2754.Calls.Wire (Ring)
open Short2755.Primary.RootGame.FitsCert (P)
attribute [local irreducible] Bank.book
open Uniform2754.Calls.Wire (Label widen unary half)
open Physical (packed owners owner_cases)
open MenuRisk (Width)

open _root_.Alias29.U2752.Signer.MenuChain (Triple unpack absorb)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache (Fill)
open _root_.Alias29.Images.FieldTree (or57')

abbrev Limb := BitVec 64

theorem shift62 (x : Limb) : (x <<< (62:Nat)).toNat = x.toNat % 4 * 2^62 := by
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  omega

theorem shift63 (x : Limb) : (x <<< (63:Nat)).toNat = x.toNat % 2 * 2^63 := by
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  omega

theorem glue62 (x y : Limb) :
    ((x >>> (2:Nat)) ||| (y <<< (62:Nat))).toNat =
      x.toNat / 4 + y.toNat % 4 * 2^62 := by
  have lt : x.toNat / 4 < 2^62 := by have := x.isLt; omega
  rw [BitVec.toNat_or,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,shift62,
    ← Nat.shiftLeft_eq,Nat.or_comm,← Nat.shiftLeft_add_eq_or_of_lt lt,Nat.shiftLeft_eq,Nat.add_comm]

theorem glue63 (x y : Limb) (lt : x.toNat < 2^63) :
    (x ||| (y <<< (63:Nat))).toNat = x.toNat + y.toNat % 2 * 2^63 := by
  rw [BitVec.toNat_or,shift63,← Nat.shiftLeft_eq,Nat.or_comm,
    ← Nat.shiftLeft_add_eq_or_of_lt lt,Nat.shiftLeft_eq,Nat.add_comm]

theorem glueHigh (x y : Limb) :
    ((x >>> (1:Nat)) ||| (y <<< (63:Nat))).toNat = x.toNat / 2 + y.toNat % 2 * 2^63 := by
  rw [glue63] <;> rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  have := x.isLt; omega

theorem glueMiddle (x y z : Limb) (hy : y.toNat < 2) :
    ((x >>> (2:Nat)) ||| (y <<< (62:Nat)) ||| (z <<< (63:Nat))).toNat =
      x.toNat / 4 + y.toNat * 2^62 + z.toNat % 2 * 2^63 := by
  rw [glue63] <;> rw [glue62,Nat.mod_eq_of_lt (show y.toNat < 4 by omega)]
  have := x.isLt
  omega

theorem tripleVal (x : Triple) : (projectTriple x).val =
    x.lo.toNat + x.mid.toNat * 2^64 + x.hi.toNat % 2 * 2^128 := by
  change ((x.hi.extractLsb' 0 1 ++ x.mid) ++ x.lo).toNat = _
  rw [BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt x.lo.isLt,
    BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt x.mid.isLt,
    Nat.shiftLeft_eq,Nat.shiftLeft_eq,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
  omega

#print axioms shift62
#print axioms shift63
#print axioms glue62
#print axioms glue63
#print axioms glueHigh
#print axioms glueMiddle
#print axioms tripleVal

open ShrincsGolfCandidate.S2795.Wire (packWords packWords_toNat)
open _root_.Alias29.U2752.Signer.MenuChain (packet query)

theorem address (hdr tag : Limb) (x y : Triple) (small : y.hi.toNat < 2)
    (u : Ring) (head : hdr.toNat = 231 + u.p.val * 2^8)
    (serial : tag.toNat = u.serial) (left : projectTriple x = u.x)
    (right : projectTriple y = u.y) : query hdr tag x y = ringQuery u := by
  suffices eq : packWords 8 (packet hdr tag x y) = BitVec.ofNat 512 u.packet from
    congrArg (fun v : BitVec 512 => (⟨0,v⟩ : Query)) eq
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt u.bound,Ring.packet,← left,← right,
    tripleVal,tripleVal,Nat.mod_eq_of_lt small]
  simp only [packWords_toNat,Finset.sum_range_succ,Finset.sum_range_zero,packet,
    shift62,glue62,glueMiddle _ _ _ small,glueHigh,head,serial,
    show (0 : Limb).toNat = 0 from rfl]
  omega

#print axioms address
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
