import ReaderInstalledDeep2752
import ReaderInstalledSeed2752
import VerifierRootWordBounds
import VerifierCombineWords

/-! See ReaderInstalledProducer2752 §26. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Compiler.Tape.ReaderService.Account (deepOperand)
open _root_.Alias29.U2752.Verifier
open _root_.Alias29.U2752.Signer.Scan.RingRows.Twin (seedNode)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

theorem seedAmount (x : BitVec 256) :
    RootWords.amount (seedNode x) = x.toNat % 2^128 := by
  simp only [RootWords.amount,seedNode,BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero,Nat.shiftRight_eq_div_pow,BitVec.toNat_zero]
  omega

theorem replyAmount (x : BitVec 256) (r : BitVec 64) (nz : r ≠ 0) :
    RootWords.amount (Unary.decode x r) =
      x.toNat % 2^121 + (x.toNat / 2^128 % 2^64 % r.toNat)*2^121 := by
  let a := x.extractLsb' 0 64
  let b := x.extractLsb' 64 64
  let d := rv64_remu (x.extractLsb' 128 64) r
  have limbs : Combine.limbs (Unary.decode x r).lo (Unary.decode x r).mid
      (Unary.decode x r).high = Combine.value 121 a b d :=
    Combine.wide a b d 121 (by decide) (by decide)
  have same (y : Unary.Node) :
      RootWords.amount y = Combine.limbs y.lo y.mid y.high := by
    unfold RootWords.amount Combine.limbs
    ring
  rw [same,limbs]
  simp only [Combine.value,Combine.low,a,b,d,rv64_remu_toNat _ _ nz,
    BitVec.extractLsb'_toNat,Nat.shiftRight_zero,Nat.shiftRight_eq_div_pow]
  omega

theorem nodeOfAmount {l : Lab} {v : Unary.Node} (e : RootWords.amount v = l.val) :
    Unpack.node l.val = v := by
  have fit : RootWords.Fits v := by
    unfold RootWords.Fits
    unfold RootWords.amount at e
    have bound : l.val < 2^129 := l.isLt
    omega
  rw [← e]
  exact RootWords.to_words fit

theorem deepSeedNode (l : Loc) (x : BitVec 256)
    (seed : l.2.1.val = 45 ∧ l.2.2.2.val = 35) :
    Unpack.node (deepOperand l x.toFin).val = seedNode x := by
  apply nodeOfAmount
  rw [deepOperand,if_pos seed]
  exact seedAmount x

theorem deepReplyNode (l : Loc) (x : BitVec 256)
    (ordinary : ¬ (l.2.1.val = 45 ∧ l.2.2.2.val = 35)) :
    Unpack.node (deepOperand l x.toFin).val = Unary.decode x
      (if l.2.1.val = 45 ∧ l.2.2.2.val = 34 then 135 else 131) := by
  apply nodeOfAmount
  rw [deepOperand,if_neg ordinary,Uniform2754.Compiler.Tape.ReaderService.SitePlan.outputLabel]
  split
  · exact replyAmount x 135 (by decide)
  · exact replyAmount x 131 (by decide)

#print axioms seedAmount
#print axioms replyAmount
#print axioms nodeOfAmount
#print axioms deepSeedNode
#print axioms deepReplyNode
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
