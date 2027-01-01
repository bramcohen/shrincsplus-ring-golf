import Uniform2752NonceWinnerColumns
import Alias29ColumnSaltSwap

/-! NoncePosteriorStart2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (size programs)
open Channel Channel.Live Uniform2752.Reader.PM
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Alias29.U2754.Images
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] Bank.book

open _root_.Alias29.U2752 (legacy2752)
namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    [MemberTab (Member F T a D R) D]
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (d : DirectData (Member F T a D R)) (f : OwnerInputs (Member F T a D R))
    (hb : Bank.book ⊆ D) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)


open Short2755.Primary.RootGame.Alias29.External (Game config)
open Short2755.Primary.RootGame.Alias29.External.Projection
  (Starts DigTab opening writeStart writeNat start_write)

variable {X : Type} (e : Member F T a D R → X)
    (H : X → Starts × DigTab) (A : X → Message → BitVec 256)
    (G : X → Game _root_.Alias29.Digest.Answer)

def posteriorData : DirectData (Member F T a D R) :=
  { d with row := fun t =>
      let r := d.row t
      { r with signing := { r.signing with
          game := G (e t)
          salt := fun m => writeStart (A (e t) m) ((H (e t)).1 m) } } }

theorem posteriorOrdered (ordered : orderedData d (offerInputs input f) = d) :
    let d' := posteriorData d e H A G
    orderedData d' (offerInputs input f) = d' := by
  intro d'
  apply orderedData_eq input d' f
  · exact congrArg DirectData.cache ordered.symm
  · exact congrArg DirectData.quarterExam ordered.symm

variable (t : Member F T a D R)

theorem posteriorStart :
    let W := winnerOrdered input (posteriorData d e H A G) f hb Q
    starts (directRows W hb t).signing.salt = (H (e t)).1 := by
  intro W
  funext m
  exact start_write (A (e t) m) ((H (e t)).1 m)

theorem posteriorGame :
    let W := winnerOrdered input (posteriorData d e H A G) f hb Q
    (directRows W hb t).signing.game = G (e t) := rfl

theorem posteriorSalt (head : (H (e t)).1 = starts (A (e t))) :
    let W := winnerOrdered input (posteriorData d e H A G) f hb Q
    (directRows W hb t).signing.salt = A (e t) := by
  intro W
  funext m
  change writeStart (A (e t) m) ((H (e t)).1 m) = A (e t) m
  rw [head]
  apply BitVec.eq_of_toNat_eq
  rw [writeNat,starts,_root_.Alias29.Contest.SaltWire.start,ZMod.val_natCast]
  rw [Nat.mul_comm]
  exact Nat.div_add_mod _ _

theorem posteriorOpening (h : Hash) :
    let W := winnerOrdered input (posteriorData d e H A G) f hb Q
    let r := directRows W hb t
    r.signing.digest r.menu h = (H (e t)).2 →
      opening (config r.signing.game) (starts r.signing.salt) (r.signing.digest r.menu h) =
        opening (config (G (e t))) (H (e t)).1 (H (e t)).2 := by
  intro W r dig
  have st : starts r.signing.salt = (H (e t)).1 := posteriorStart input d f hb Q e H A G t
  have gm : r.signing.game = G (e t) := rfl
  rw [dig,st,gm]

#print axioms posteriorOpening
#print axioms posteriorOrdered
#print axioms posteriorStart
#print axioms posteriorGame
#print axioms posteriorSalt
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
