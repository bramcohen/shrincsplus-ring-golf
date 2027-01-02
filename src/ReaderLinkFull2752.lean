import ReaderLinkExposure2752
import ReaderLinkPool2752

/-! ReaderLinkFull2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
open ShrincsGolf Finset
open Uniform2754.Menu (Answer)
open Short2755.Windows (floorQ)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 10000
set_option maxRecDepth 16000

variable {N : ℕ}

open _root_.Alias29.U2754.Images
open _root_.Alias29.U2752.PacketClassifier (classifyQuery)
open _root_.Alias29.U2752.Coupled (Cells)
open _root_.Uniform2752.Reader.PM
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (treeKind class_cell upperTag)
namespace Exposure

variable {D : Finset Query} {M : ℕ} {B : Type}
    (setup : B → TableScan D M) (scan : Frame B D → TableScan D N)
    (rules : Frame B D → Records)

def freshRead (b : B) (f : Tab D) (i : Fin N) (q : Query) (v : BitVec 256) :=
  q ∈ hidden D (used (setup b) f) ∧ (scan (frame setup b f)).trace.read f i q v

theorem read_eq (b : B) (f : Tab D) :
    let H := profile setup scan rules
    let e := frame setup b f
    (H.trace e).read (f ∘ treeCells (H.inside e)) = freshRead setup scan b f := by
  intro H e
  funext i q v
  apply propext
  constructor
  · rintro ⟨c,hit,rfl,rfl⟩
    exact ⟨c.property,treeCells (H.inside e) c,
      (first_at setup scan rules b f i c).mp hit,rfl,rfl⟩
  · rintro ⟨mem,c,hit,rfl,rfl⟩
    let d : Cells (hidden D (used (setup b) f)) := ⟨c.val,mem⟩
    exact ⟨d,(first_at setup scan rules b f i d).mpr hit,rfl,rfl⟩

def exceptions (b : B) (f : Tab D) :=
  (rules (frame setup b f)).Exception (freshRead setup scan b f)

theorem event_eq (b : B) (f : Tab D) :
    (profile setup scan rules).event b f = ind (exceptions setup scan rules b f) := by
  let H := profile setup scan rules
  let e := frame setup b f
  change ind ((rules e).Exception ((H.trace e).read (f ∘ treeCells (H.inside e)))) = _
  have eq : (H.trace e).read (f ∘ treeCells (H.inside e)) = freshRead setup scan b f :=
    read_eq setup scan rules b f
  rw [eq]
  rfl

open OracleComp Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (size)
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000

theorem population {Ω V E : Type} [Fintype Ω] [Fintype E]
    {Y : Draw Ω Empty V N D} {a : Adversary size}
    {sites : ∀ sk b, request (installationSeed sk) b ∈ D}
    (u : PoolReadout Y a sites E)
    (pre : PoolReadout.Basis a E → TableScan D M)
    (pub : Frame (PoolReadout.Basis a E) D → TableScan D N)
    (policy : Frame (PoolReadout.Basis a E) D → Records)
    (cap : N ≤ 2^127) :
    (∑ w, ∑ i, ∑ j, ind (exceptions pre pub policy (u.index (w,i,j)).1 (Y.lastTable w i j))) ≤
      ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) * (6 * (N : ℚ) * floorQ^2) := by
  refine pool_bound u (profile pre pub policy) _ cap ?_
  intro w i j hit
  rw [event_eq]
  simp [ind, hit]

#print axioms read_eq
#print axioms event_eq
#print axioms population
end Exposure
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
