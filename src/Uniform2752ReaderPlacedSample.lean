import Uniform2752ReaderPlacedWalk
import Uniform2752ReaderTwoBases
import Uniform2752ReaderRefresh
import Uniform2752CoupledInstall
import ReaderInitialLaw2752

/-! Read the finite installed sample directly from a placed table.
The discarded words may depend on the placement, subject to the
separate averaged base law. -/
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

namespace FourLeaf
open ReaderService.Panel
open _root_.Uniform2752.Machine (ReaderBase ReaderSample installBase)
open _root_.Uniform2752.Reader.Refresh (restore reinstall)
open _root_.Alias29.U2754.Images (scatter)

variable {P V : Type} [Fintype P] {q : ℕ}
    (a : ShrincsGolf.Adversary SignerLog.sub.sizes)
    (v : P → FourLeaf V) (game : P → Game Answer)
    (r : P → Starts) (H : P → DigTab) (sk : SecretKey) (I : P → Hash)
    (D : Finset Query) (σ : SecretKey → BitVec 128)
    (sites : ∀ k j, _root_.Alias29.U2754.Images.request (σ k) j ∈ D)
    (raw : P → RawTable) (coins : P → Coins) (z : P → ↥D → BitVec 256)

abbrev Trial := PreparedLeaf.Completions (fun i => (v i).prepared) game r H (fun _ => sk) I

def restoredBase (c : Trial v game r H sk I) : ReaderBase D :=
  (raw c.1, restore (σ sk) D (z c.1) c.2.val, coins c.1)

def observation (d : Tape q) (c : Trial v game r H sk I) : ReaderSample D :=
  (sk, raw c.1, (fun j : ↥D =>
    (v c.1).prepared.installed a (game c.1) (r c.1,H c.1,d) sk c.2.val j.val), coins c.1)

variable (high : (σ sk).toNat = sk.toNat / 2^128)
    (entry : ∀ i j, I i (_root_.Alias29.U2754.Images.request (σ sk) j) = scatter (raw i) j)

include high entry in
theorem observe_before (c : Trial v game r H sk I) :
    installBase D σ sites sk (restoredBase v game r H sk I D σ raw coins z c) =
      (sk,raw c.1,(fun j : ↥D => c.2.val j.val),coins c.1) := by
  have eq := reinstall (σ sk) D (sites sk) (raw c.1) (z c.1) c.2.val (fun j =>
    (c.2.property.2 _ (request_gen sk (σ sk) j high)).trans (entry c.1 j))
  exact congrArg (fun t => (sk,raw c.1,t,coins c.1)) eq

include high entry in
theorem placed_marginal (lo : 4 ≤ q)
    (recOK : ∀ i, RecShape (v i).data.R) (upOK : ∀ i, UpShape (v i).data.U) :
    Matched lo (C := fun _ => Trial v game r H sk I)
      (fun _ c => installBase D σ sites sk (restoredBase v game r H sk I D σ raw coins z c))
      (observation a v game r H sk I D raw coins) := by
  have before : (fun _ : Tape q => fun c : Trial v game r H sk I =>
      installBase D σ sites sk (restoredBase v game r H sk I D σ raw coins z c)) =
      (fun _ c => (sk,raw c.1,(fun j : ↥D => c.2.val j.val),coins c.1)) :=
    funext fun _ => funext (observe_before v game r H sk I D σ sites raw coins z high entry)
  rw [before]
  exact placed_destination a v game r H (fun _ => sk) I lo recOK upOK
    (fun i _ T => (sk,raw i,(fun j : ↥D => T j.val),coins i))

end FourLeaf
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
