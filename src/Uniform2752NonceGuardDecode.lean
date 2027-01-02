import Uniform2752NonceCanonical

/-! Recover the radix 135 guard and the low 128 seed bits. See NonceCount2752.md. -/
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

open ShrincsGolf.Riscv RiscvZkvm.Rv64
open _root_.Alias29.U2752.Signer.Scan.RingRows (w)
open _root_.Alias29.U2752.Signer.Scan.RingRows.Twin (initial pairQuery parentAt closeAt)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache (nodeOf menuPair menuUnary)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Calls.Wire (Position)
open Bottom (Row Site Degree)

open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

theorem decode135 (a : Word) :
    _root_.Alias29.U2752.Verifier.Unary.decode a 135 = limbs (Bottom.guardWord a.toFin) := by
  let m := a.extractLsb' 64 64
  let bot := (m <<< (7:Nat)) >>> (7:Nat)
  let r := rv64_remu (a.extractLsb' 128 64) 135
  have rad : r.toNat = (a.extractLsb' 128 64).toNat % 135 := by
    unfold r
    rw [rv64_remu_toNat _ _ (by decide),show (135 : Limb).toNat = 135 by decide]
  have small : bot.toNat < 2^57 := by
    unfold bot
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    have := (m <<< (7:Nat)).isLt
    omega
  let v := a.toNat % 2^121 + (a.toNat / 2^128 % 2^64 % 135) * 2^121
  change _root_.Alias29.U2752.Verifier.Unary.Node.mk (a.extractLsb' 0 64) (bot ||| (r <<< (57:Nat))) (r >>> (7:Nat)) =
    _root_.Alias29.U2752.Verifier.Unary.Node.mk (BitVec.ofNat 64 v) (BitVec.ofNat 64 (v / 2^64)) (BitVec.ofNat 64 (v / 2^128))
  have mid := or57' r bot small
  rw [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow] at rad
  have top : v / 2^128 = r.toNat / 128 := by
    unfold v
    rw [show (2:Nat)^128 = 2^121 * 128 by decide] at *
    rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by decide),
      Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)),Nat.zero_add,rad]
  congr 1 <;> apply BitVec.eq_of_toNat_eq
  · simp only [v,BitVec.extractLsb'_toNat,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]
    omega
  · rw [mid,BitVec.toNat_ofNat]
    simp only [bot,m,v,BitVec.extractLsb'_toNat,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,
      Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,rad]
    omega
  · rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat,top]
    have := r.isLt
    omega

theorem decodeSeed (a : Word) :
    _root_.Alias29.U2752.Verifier.Unary.Node.mk (a.extractLsb' 0 64) (a.extractLsb' 64 64) 0 =
      limbs (Bottom.firstWord a.toFin) := by
  change _ = _root_.Alias29.U2752.Verifier.Unary.Node.mk (BitVec.ofNat 64 (a.toNat % 2^128))
    (BitVec.ofNat 64 (a.toNat % 2^128 / 2^64)) (BitVec.ofNat 64 (a.toNat % 2^128 / 2^128))
  congr 1 <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.extractLsb'_toNat,BitVec.toNat_ofNat,show (0 : Limb).toNat = 0 from rfl,Nat.shiftRight_eq_div_pow] <;>
    omega

#print axioms decode135
#print axioms decodeSeed

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
