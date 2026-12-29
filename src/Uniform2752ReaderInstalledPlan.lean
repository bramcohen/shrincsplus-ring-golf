import Uniform2752ReaderLogBoard
import Uniform2752ReaderJointLaw

/-! A completion witnessed by the actual installed table of each prepared
leaf satisfies the local hypothesis of the joint matching theorem. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open CellChoice.Build KeyTail Final2754 Final2754P.Interval
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open _root_.Uniform2752.Reader.Prep
open _root_.Uniform2752.Reuse.Mask
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2752
open _root_.Alias29.Contest (machinePrograms)
open Strong2754.Physical (decoderP)


open ReaderService
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ind)
attribute [local irreducible] frame
open _root_.Alias29.U2754.DigestP (Carry)
open _root_.Alias29.U2754.Digest (Answer)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open ShrincsGolf (Query Hash SecretKey)


namespace PreparedLeaf
open _root_.Alias29.U2752.Coupled
open ReaderService.Panel

variable {P B : Type} [Fintype P] {q : ℕ}
    (a : ShrincsGolf.Adversary SignerLog.sub.sizes)
    (p : P → PreparedLeaf) (g : P → Game Answer)
    (r : P → Starts) (H : P → DigTab) (sk : P → SecretKey)
    (bg : P → Hash) (read : P → Tape 4 → Hash → B)

abbrev freeAt (i : P) := Nfree (p i).freeSet (sk i)

def schedule (i : P) (head : Tape 4) :
    Adaptive (A := BitVec 256) (freeAt p sk i) (q-4) :=
  let sv := schema ((p i).layer (g i) (q := 4) (r i,H i,head))
  sched (n := q-4) sv.service (p i).freeSet ((p i).tree a q) Desk.labels (sk i)
    (uses_schema sv)

theorem installed_match (lo : 4 ≤ q)
    {C : Tape q → Type} (index : ∀ d, C d ≃ Assignments (freeAt p sk))
    (x y : ∀ d, C d → B)
    (before : ∀ d c, let z := index d c;
      x d c = read z.1 (firstFour lo d) (fillFree (bg z.1) z.2))
    (after : ∀ d c, let z := index d c;
      y d c = read z.1 (firstFour lo d)
        ((p z.1).installed a (g z.1) (r z.1,H z.1,d) (sk z.1) (fillFree (bg z.1) z.2))) :
    Matched lo x y := by
  let plan : ExchangePlan B C :=
    { P := P, N := freeAt p sk, S := schedule (q := q) a p g r H sk,
      bg := bg, read := read, index := index }
  exact Or.inr ⟨plan,before,after⟩

end PreparedLeaf
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
