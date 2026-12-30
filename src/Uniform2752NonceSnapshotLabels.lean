import Uniform2752NonceSnapshotDeep

/-! Recover all labels and ticket availability from the retained reader. See NonceRun2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open CappedWriter (Trial programs PanelData)
open Channel Channel.Live
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open _root_.Alias29.Contest (extend)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book
variable {V Ω C : Type} {D : Finset Query} {N : ℕ}
    (B : Draw Ω Empty V N D)
    (baseOf : Ω × Half × Half → C) (table : Ω × Half × Half → Tab D)
    (secret : C → SecretKey) (tr : Ω × Half × Half → Trial Empty)
open _root_.Alias29.U2752
open Short2755.Primary.RootGame.Alias29.External.Projection (frame frame_msg)
variable {d : Menu V} {S : Loc → BitVec 256} {h H : Hash}
    {sk : SecretKey} {G : ReaderGateP CappedWriter.size Empty V}

theorem savedLabels (a : Attached d S h sk G) (keep : Keeps G D H)
    (cover : ∀ c, deepQuery c ∈ D) (p : P) :
    U (sampled sk (snapshot p D H)) (snapshot p D H) = U S h := by
  have eq (c : DCell) : snapshot p D H (deepQuery c) = H (deepQuery c) :=
    snapshotRead p H _ (cover c) (deepAway p c)
  refine (seed_congr _ S (snapshot p D H) ?_).trans (labels_eq S h (snapshot p D H) ?_).symm
  · intro l seed
    exact (eq (seedCell sk l)).trans (readSeed a keep cover l seed)
  · intro l ok ns
    exact ((eq (l,operands (U S h) l)).trans (readDeep a keep cover l ok ns)).symm

theorem savedRelease (a : Attached d S h sk G) (keep : Keeps G D H)
    (messages : ∀ r m, msg r m ∈ D) (p : P) :
    G.zavail = d.release (snapshot p D H) := by
  have same (es : History CappedWriter.size) :
      tickets d.point (snapshot p D H) es = tickets d.point H es := by
    funext q
    apply Set.ext
    intro t
    simp only [tickets,Set.mem_setOf_eq,Issued.SplitSalt.ask]
    apply exists_congr
    intro m
    apply exists_congr
    intro sig
    have away : Away p (msg (Signer.IssueWire.wire.salt sig) m) :=
      framedAway _ _ (by rw [frame_msg]; rfl)
    rw [snapshotRead p H _ (messages _ m) away]
  rw [release_eq a keep messages]
  funext es l
  unfold Menu.release available
  rw [same es]

#print axioms savedLabels
#print axioms savedRelease
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
