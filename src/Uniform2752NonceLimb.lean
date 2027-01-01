import Uniform2752NonceExtract
import ReaderPhysicalFills2752

/-! Read the exact projected label from the three stored limbs at every fill degree. See NonceCount2752.md. -/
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

def projectTriple (x : Triple) : Label :=
  ((x.hi.extractLsb' 0 1 ++ x.mid) ++ x.lo).toFin

theorem decodeTriple (a : Word) : projectTriple (unpack a) = wireLabel (project a) := by
  let lo := a.extractLsb' 0 64
  let m := a.extractLsb' 64 64
  let r := BitVec.ofNat 64 ((a.extractLsb' 128 64).toNat % 131)
  let top := (r >>> (7:Nat)).extractLsb' 0 1
  let bot := (m <<< (7:Nat)) >>> (7:Nat)
  have small : bot.toNat < 2^57 := by
    unfold bot
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    have := (m <<< (7:Nat)).isLt
    omega
  apply Fin.ext
  change ((top ++ (bot ||| (r <<< (57:Nat)))) ++ lo).toNat =
    a.toNat % 2^121 + (a.extractLsb' 128 64).toNat % 131 * 2^121
  rw [BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt lo.isLt,
    BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt (bot ||| (r <<< (57:Nat))).isLt,
    or57' _ _ small]
  simp only [top,bot,lo,m,r,BitVec.extractLsb'_toNat,BitVec.toNat_ushiftRight,
    BitVec.toNat_shiftLeft,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,BitVec.toNat_ofNat]
  omega

theorem fillLabel (q : Hash) (f : Fill) (e : ℕ) (he : e ≤ 7) :
    f.label q e = wireLabel (project (q (f.input q e))) := by
  change projectTriple (f.node q e) = _
  rcases Nat.eq_or_lt_of_le he with rfl|lt
  · rw [Fill.node_top,Fill.start,absorb,Fill.input,if_pos rfl]
    exact decodeTriple _
  · rw [Fill.node_next q f lt,absorb,Fill.input,if_neg (Nat.ne_of_lt lt)]
    exact decodeTriple _

#print axioms decodeTriple
#print axioms fillLabel
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
