import Uniform2752NoncePoolReadout

/-! A product rearrangement retains multiplicity at every key. See NonceCount2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open CappedWriter (Trial size programs)
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open _root_.Alias29.Contest (extend footprint)
open _root_.Alias29.U2752.SignerLog (sub)
open Uniform2752.Reader.Program (queryList)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
open Uniform2752.Reader.PM
open _root_.Alias29.Contest (machinePrograms)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.SignerLog.CapIssue (packetKey)
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.Images.Pk (root merge repeatQ repeats)
open _root_.Alias29.U2754.Images
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)


open Finset
open _root_.Alias29.U2754.Images (request unpackCoefficients install RawTable select gather read_installed)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling

namespace PoolReadout
variable {Ω V E : Type} {n : ℕ} {D : Finset Query} {B : Draw Ω Empty V n D}
    {a : Adversary size} {sites : ∀ sk b, request (installationSeed sk) b ∈ D}
    (u : PoolReadout B a sites E)

abbrev Basis (a : Adversary size) (E : Type) :=
  Half × Half × Tickets (rawMass unpackCoefficients) × Tickets (coinSample a).law.wt × E

def secret (b : Basis a E) : SecretKey := key b.1 b.2.1
def raw (b : Basis a E) : RawTable := b.2.2.1.1
def tape (b : Basis a E) : Coins := (coinSample a).out b.2.2.2.1.1

def index : (Ω × Half × Half) ≃ Basis a E × Unit × Tab D where
  toFun z :=
    let t := u.pool z.2.1 z.2.2 z.1
    ((z.2.1,z.2.2,t.1,t.2.2),(),t.2.1)
  invFun y :=
    let b := y.1
    ((u.pool b.1 b.2.1).symm (b.2.2.1,y.2.2,b.2.2.2),b.1,b.2.1)
  left_inv := by
    rintro ⟨w,i,j⟩
    exact Prod.ext ((u.pool i j).symm_apply_apply w) rfl
  right_inv := by
    rintro ⟨⟨i,j,r,c,e⟩,⟨⟩,x⟩
    dsimp only
    rw [(u.pool i j).apply_symm_apply]

def split (_ : Basis a E) (_ : Unit) : Tab D ≃ Tab D × Unit where
  toFun t := (t,())
  invFun := Prod.fst
  left_inv _ := rfl
  right_inv _ := rfl

def identity (_ : Basis a E) (_ : Unit) : Equiv.Perm (Tab D) := Equiv.refl _

def shuffle (_ : Basis a E) : Tab D ≃ Unit × Tab D where
  toFun t := ((),t)
  invFun := Prod.snd
  left_inv _ := rfl
  right_inv _ := rfl

def seed (b : Basis a E) := installationSeed (secret b)
theorem cover (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (b : Basis a E) (i : Address) : request (seed b) i ∈ D := sites _ _

theorem destinationAt (z : Ω × Half × Half) :
    destination (C := fun _ : Basis a E => Tab D) (R := fun _ _ => Unit)
      split identity shuffle seed (cover sites) raw u.index z = lastTableAt B z :=
  (u.last z.1 z.2.1 z.2.2).symm

theorem secretAt (z : Ω × Half × Half) :
    secret (u.index z).1 = key z.2.1 z.2.2 := rfl

theorem tapeAt (z : Ω × Half × Half) :
    B.coins z.1 = tape (u.index z).1 := u.coins z.1 z.2.1 z.2.2

theorem commonCoins (y z : Ω × Half × Half) (eq : (u.index y).1 = (u.index z).1) :
    B.coins y.1 = B.coins z.1 :=
  (u.tapeAt y).trans ((congrArg tape eq).trans (u.tapeAt z).symm)

#print axioms index
#print axioms cover
#print axioms destinationAt
#print axioms secretAt
#print axioms tapeAt
#print axioms commonCoins
end PoolReadout

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
