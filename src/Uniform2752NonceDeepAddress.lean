import Uniform2752NonceCanonical

/-! Identify the actual unary and pair calls at every deep location. See NonceCount2752.md. -/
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

open ShrincsGolfCandidate.S2795.Wire (packWords packWords_toNat)
open _root_.Alias29.U2752.Signer.MenuChain (packet query zero)

variable {p : Position} {hd : Limb} (head : hd.toNat = 231+p.val*2^8)
    (j : Bottom.Row) (i : Site) (d : Degree)

include head in
theorem deepAddress (tag : Limb) (serial : tag.toNat = Bottom.serial j i d)
    (x y : Triple) (small : y.hi.toNat < 2) :
    query hd tag x y =
      deepQuery ((p,j,i,d),projectTriple x,projectTriple y) := by
  let c := Bottom.packet p j i d (projectTriple x) (projectTriple y)
  suffices eq : packWords 8 (packet hd tag x y) = BitVec.ofNat 512 c.val from
    congrArg (fun v : BitVec 512 => (⟨0,v⟩ : Query)) eq
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt c.isLt]
  simp only [c,Bottom.packet,tripleVal,Nat.mod_eq_of_lt small,
    packWords_toNat,Finset.sum_range_succ,Finset.sum_range_zero,packet,
    shift62,glue62,glueMiddle _ _ _ small,glueHigh,head,serial,
    show (0 : Limb).toNat = 0 from rfl]
  omega

theorem deepSerial :
    (w (initial i.val j.val+256*d.val)).toNat = Bottom.serial j i d := by
  have := j.property
  simp only [w,initial,BitVec.toNat_ofNat,Bottom.serial]
  omega

include head in
theorem pairAt (x y : Lab) :
    pairQuery hd (w (initial i.val j.val+256*d.val)) (limbs x) (limbs y) =
      deepQuery ((p,j,i,d),x,y) := by
  have e := deepAddress head j i d _ (deepSerial j i d)
    (asTriple (limbs x)) (asTriple (limbs y)) (limbsSmall y)
  rw [projectLimbs,projectLimbs,menuPair] at e
  exact e

include head in
theorem unaryAt (x : Lab) :
    _root_.Alias29.U2752.Verifier.Unary.query hd (_root_.Alias29.U2752.Verifier.Unary.tag (w (initial i.val j.val)) d.val) (limbs x) =
      deepQuery ((p,j,i,d),x,0) := by
  have e := deepAddress head j i d _ (deepSerial j i d)
    (asTriple (limbs x)) zero (by decide)
  rw [projectLimbs,menuUnary,w,BitVec.ofNat_add] at e
  exact e

#print axioms deepAddress
#print axioms deepSerial
#print axioms pairAt
#print axioms unaryAt

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
