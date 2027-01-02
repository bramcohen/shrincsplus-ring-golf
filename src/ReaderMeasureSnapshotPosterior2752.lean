import ReaderMeasureInstalledService2752
import Uniform2752NonceInstalledPosterior
import Uniform2752NonceAllRowMenu
import Uniform2752NoncePrefixMask

/-! The paid posterior and row recipe over a measured snapshot. -/
namespace Uniform2752.Reader.ConcreteKernel.DecodedKernel

open ShrincsGolf
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid (Tables)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 20000

variable {B X : Type} [Fintype B] [Fintype X] {D : Finset Query}
    {K : B → Tables D → X → ℚ} (dk : DecodedKernel K)
    (b : B) (old reference : Tables D)

/-- Move the uniform slot while preserving the decoded payload. Only an
equality at each realized old value is needed. -/
def slotTransport (weights : ∀ i : Fin dk.N,
    K b reference (dk.dec b old i) = K b old (dk.dec b old i)) : Equiv.Perm (Fin dk.N) := by
  let move (i : Fin dk.N) : Fin dk.N :=
    (dk.fiberEquiv b old reference (dk.dec b old i) (weights i) ⟨i, rfl⟩).1
  have read (i : Fin dk.N) : dk.dec b reference (move i) = dk.dec b old i :=
    (dk.fiberEquiv b old reference (dk.dec b old i) (weights i) ⟨i,rfl⟩).2
  refine Equiv.ofBijective move (Finite.injective_iff_bijective.mp ?_)
  intro i j same
  have payload : dk.dec b old j = dk.dec b old i := by
    rw [← read j, ← read i, same]
  have castMove (x : X) (readJ : dk.dec b old j = x)
      (weight : K b reference x = K b old x) :
      (dk.fiberEquiv b old reference x weight ⟨j,readJ⟩).1 = move j := by
    cases readJ
    rfl
  have sameFiber :
      dk.fiberEquiv b old reference (dk.dec b old i) (weights i) ⟨i,rfl⟩ =
        dk.fiberEquiv b old reference (dk.dec b old i) (weights i) ⟨j,payload⟩ := by
    apply Subtype.ext
    exact same.trans (castMove _ payload _).symm
  exact congrArg Subtype.val ((dk.fiberEquiv b old reference _ (weights i)).injective sameFiber)

theorem slotTransport_dec (weights : ∀ i : Fin dk.N,
    K b reference (dk.dec b old i) = K b old (dk.dec b old i)) (i : Fin dk.N) :
    dk.dec b reference (dk.slotTransport b old reference weights i) = dk.dec b old i :=
  (dk.fiberEquiv b old reference (dk.dec b old i) (weights i) ⟨i,rfl⟩).2

#print axioms slotTransport_dec

end
end Uniform2752.Reader.ConcreteKernel.DecodedKernel

namespace Uniform2752.Reader.Prep.Measure.Snapshot

open ShrincsGolf
open Alias29.U2752 (legacy2752 SignerLog)
open Uniform2754.Compiler (Raw)
open Uniform2754.Compiler.Tape.ReaderService (Panel)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay
  (normalized)
open Uniform2752.Reader.ConcreteKernel.InstalledPosterior (decoded kernel Payload)
open Short2755.Primary.RootGame.Alias29.External (Game)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid (Tables)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

variable (a : Adversary SignerLog.sub.sizes) (Q : ℕ)
    (input : Input legacy2752.sizes .sign)

def posteriorCoin : Draw :=
  let dk := decoded a Q input
  letI : Nonempty (Fin dk.N) := ⟨⟨0, dk.hN⟩⟩
  Draw.uniform (Fin dk.N)

def posteriorTable (u : Snapshot (domain a Q) (posteriorCoin a Q input)) : Tables (domain a Q) :=
  fun d => u.reference (bank a Q) d.val

def posteriorPayload (u : Snapshot (domain a Q) (posteriorCoin a Q input)) : Payload :=
  (decoded a Q input).dec u.raw (posteriorTable a Q input u) u.privateCoin

theorem posteriorPayload_transport (u : Snapshot (domain a Q) (posteriorCoin a Q input))
    (old : Tables (domain a Q))
    (weights : ∀ i : Fin (decoded a Q input).N,
      kernel a Q input u.raw (posteriorTable a Q input u)
          ((decoded a Q input).dec u.raw old i) =
        kernel a Q input u.raw old ((decoded a Q input).dec u.raw old i))
    (i : Fin (decoded a Q input).N)
    (slot : u.privateCoin =
      (decoded a Q input).slotTransport u.raw old (posteriorTable a Q input u) weights i) :
    posteriorPayload a Q input u = (decoded a Q input).dec u.raw old i := by
  unfold posteriorPayload
  rw [slot]
  exact (decoded a Q input).slotTransport_dec u.raw old (posteriorTable a Q input u) weights i

def posteriorSource (u : Snapshot (domain a Q) (posteriorCoin a Q input))
    (owner : SignedRow.PointOwner) (baseMenu : Menu Supplier.Var) :
    ReturnChoice.Source Supplier.Var :=
  let payload := posteriorPayload a Q input u
  let h := u.reference (bank a Q)
  { menu := SignedRow.AllRow.menu input (bank a Q) u.raw {owner with seed := payload.1} baseMenu h
    seed := payload.1
    hash := h
    raw := u.raw
    salt := payload.2.1
    pair := (normalized u.raw h).getD (0,0) }

def posteriorRow (u : Snapshot (domain a Q) (posteriorCoin a Q input))
    (owner : SignedRow.PointOwner) (baseMenu : Menu Supplier.Var)
    (game : Game _root_.Alias29.Digest.Answer) (shell : Panel SignerLog.sub.sizes Empty)
    (tree : Raw SignerLog.sub.sizes Bool) (rule : ReturnChoice.Source.ReceiptRule) :
    SignedRow Supplier.Var :=
  let source := posteriorSource a Q input u owner baseMenu
  let payload := posteriorPayload a Q input u
  let shell := match payload.2.2.2.2 with
    | none => shell
    | some selector => {shell with selector := selector}
  { signing :=
      { game := game
        pair := source.pair
        rows := source.reachedTableBy (domain a Q) rule
        salt := source.salt
        shell := shell
        selector := none
        accepted := source.Wins (domain a Q) }
    input := source.menu
    seed := source.seed
    tree := tree }

#print axioms posteriorPayload_transport
#print axioms posteriorRow

end
end Uniform2752.Reader.Prep.Measure.Snapshot
