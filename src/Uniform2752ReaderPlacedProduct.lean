import Uniform2752ReaderPlacedImage
import Uniform2752ReaderMatchProduct

/-! Match a source group to the actual four-family reader trials.
Retain a specified source readout across the permutation in addition
to the whole installed sample. -/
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

open ShrincsGolfCandidate.CodeW
variable {W A : Type} [Fintype W] [Nonempty W] [Fintype L] [Nonempty L]

theorem placed_product (lo : 4 ≤ q)
    (recOK : ∀ i, RecShape (v i).data.R) (upOK : ∀ i, UpShape (v i).data.U)
    (index : L ≃ Trial v game r H sk I)
    (label : P → A) (tag : W → A) (x : W → ReaderSample D)
    (same : ∀ f : A × ReaderSample D → ℚ, (∀ z, 0 ≤ f z) →
      umean W (fun w => f (tag w, x w)) =
        umean L (fun l => f (label (index l).1,
          initialObservation v game r H sk I D raw coins (index l)))) :
    ∃ e : Equiv.Perm (W × L),
      (∀ c, label (index (e c).2).1 = tag c.1) ∧
      (∀ c, initialObservation v game r H sk I D raw coins (index (e c).2) = x c.1) ∧
      Matched lo (C := fun _ => W × L) (fun _ c => x c.1)
        (fun d c => observation a v game r H sk I D raw coins d (index (e c).2)) := by
  obtain ⟨e,he,m⟩ := match_product (fun w => (tag w,x w))
    (fun l => (label (index l).1,initialObservation v game r H sk I D raw coins (index l)))
    Prod.snd (fun d l => observation a v game r H sk I D raw coins d (index l)) same
    (placed_image a v game r H sk I D raw coins lo recOK upOK index)
  exact ⟨e,fun c => congrArg Prod.fst (he c),fun c => congrArg Prod.snd (he c),m⟩

end FourLeaf
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
