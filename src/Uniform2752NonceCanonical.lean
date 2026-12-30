import Uniform2752NonceMachineAddress
import Uniform2752NonceQuarterLoads
import ReaderInstalledZeros2752
import ReaderOwnerChain2752

/-! Split the installed label into three canonical machine limbs. See NonceCount2752.md. -/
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
open _root_.Alias29.U2752.Verifier (Unary Forward)
open _root_.Alias29.U2752.Signer.Scan.RingRows (w)
open _root_.Alias29.U2752.Signer.Scan.RingRows.Twin (initial pairQuery parentAt closeAt)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache (nodeOf menuPair menuUnary)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Calls.Wire (Position)
open Bottom (Row Site Degree)

def limbs (x : Lab) : Unary.Node :=
  ⟨BitVec.ofNat 64 x.val,BitVec.ofNat 64 (x.val / 2^64),BitVec.ofNat 64 (x.val / 2^128)⟩

theorem limbsSmall (x : Lab) : (limbs x).high.toNat < 2 := by
  have := x.isLt
  simp only [limbs,BitVec.toNat_ofNat]
  omega

theorem projectLimbs (x : Lab) : projectTriple (asTriple (limbs x)) = x := by
  apply Fin.ext
  rw [tripleVal]
  simp only [limbs,asTriple,BitVec.toNat_ofNat]
  have := x.isLt
  omega

theorem limbsUnique (n : Unary.Node) (small : n.high.toNat < 2) :
    limbs (projectTriple (asTriple n)) = n := by
  cases n with
  | mk lo mid hi =>
    change hi.toNat < 2 at small
    have := lo.isLt
    have := mid.isLt
    simp only [limbs,tripleVal,asTriple]
    congr 1 <;> apply BitVec.eq_of_toNat_eq <;> rw [BitVec.toNat_ofNat] <;> omega

theorem decode131 (a : Word) :
    Unary.decode a 131 = limbs (Uniform2754.Menu.Transport.encode (Uniform2754.Menu.label a.toFin)) := by
  rw [← _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache.menuDecode]
  have e : projectTriple (unpack a) = Uniform2754.Menu.Transport.encode
      (Uniform2754.Menu.label a.toFin) := by
    rw [decodeTriple]
    apply Fin.ext
    change _ + (a.extractLsb' 128 64).toNat % 131 * 2^121 =
      a.toNat % 2^121 + a.toNat / 2^128 % 2^64 % 131 * 2^121
    rw [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
  rw [← e]
  apply (limbsUnique (nodeOf (unpack a)) _).symm
  simp only [nodeOf,unpack,_root_.Alias29.U2752.Signer.MenuChain.w,
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat]
  omega

#print axioms limbsSmall
#print axioms projectLimbs
#print axioms limbsUnique
#print axioms decode131

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
