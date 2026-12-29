import Uniform2752ReaderPlacedSample
import Uniform2752ReaderReindex

/-! The installed-only input for both_marginals. The enumerated
completion type can differ from the placement subtype. -/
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

variable {P V L : Type} [Fintype P] {q : ℕ}
    (a : ShrincsGolf.Adversary SignerLog.sub.sizes)
    (v : P → FourLeaf V) (game : P → Game Answer)
    (r : P → Starts) (H : P → DigTab) (sk : SecretKey) (I : P → Hash)
    (D : Finset Query) (raw : P → RawTable) (coins : P → Coins)

def initialObservation (c : Trial v game r H sk I) : ReaderSample D :=
  (sk,raw c.1,(fun j : ↥D => c.2.val j.val),coins c.1)

theorem placed_image (lo : 4 ≤ q)
    (recOK : ∀ i, RecShape (v i).data.R) (upOK : ∀ i, UpShape (v i).data.U)
    (index : L ≃ Trial v game r H sk I) :
    Matched lo (C := fun _ => L)
      (fun _ c => initialObservation v game r H sk I D raw coins (index c))
      (fun d c => observation a v game r H sk I D raw coins d (index c)) := by
  have match₀ := placed_destination a v game r H (fun _ => sk) I lo recOK upOK
    (fun i _ T => (sk,raw i,(fun j : ↥D => T j.val),coins i))
  exact match₀.reindex (C := fun _ => L) (fun _ => index)

end FourLeaf
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
