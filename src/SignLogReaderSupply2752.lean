import SignLogReaderPlaced2752
import SignLogReaderRetained2752
import SignLogReaderLast2752
import SignLogReaderTrace2752

/-! The sign branch of the placed population consumer. The hypotheses
refer to one retained visit and one pack invocation at this destination.
See SignLogReaderJoint2752, one placed sign. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.LogStep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open _root_.Alias29.Contest
open _root_.Alias29.U2752
open _root_.Alias29.U2752.SignerLog.Reader (Trace Final)
open _root_.Alias29.U2752.SignerLog.Reader.CapReplay (Success decoded raw)
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection
  (msg Dig Starts DigTab opening)
open ReaderService
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000
attribute [local irreducible] msg

local notation "Sz" => SignerLog.sub.sizes
local notation "Pg" => machinePrograms SignerLog.sub
local notation "Point" => Uniform2752.Digest.Place
local notation "Nonce" => Short2755.Primary.RootGame.Counter92.Salt

variable {V Ω : Type} {Q : Nat}
  (Δ : Ω → Deep Sz Empty) (d : Ω → Tp (Q-4)) (t : Ω → Raw Sz Bool)
  (x : Ω → Empty × Coord → Label)
  (G : Ω → Fin (2^128) → Fin (2^128) → ReaderGateP Sz Empty V)
  (ω : Ω) (a b : Fin (2^128)) (s : SitePlan Sz) (D : Dig) (r : Starts) (H : DigTab)

structure Visit (es : History Sz) (m : Message) where
  Out : Type
  mark : Uniform2752.Digest.Mark
  visit : Nonce → BitVec 256 → Point → OracleComp HashSpec (Uniform2754.Calls.Digest.Stage ⊕ Out)
  base : Nonce
  fs : Uniform2752.Loop.History Point
  idx : Nat
  point : Point
  out : Out
  success : Success mark visit m base (gridDestP Δ d t x G ω a b) out idx fs.length fs point
  keep : Point → Bool
  O : Type
  stages : Nonce → BitVec 256 → Uniform2752.SignRows.Stages O Out
  dom : Finset Query
  common : Set dom
  regions : Nat → Point → Set dom
  start : MachineState
  replay : Uniform2752.GiveUp.Phys.ReplayFacts start visit stages common regions
  retained : _root_.Alias29.U2752.SignerLog.Reader.CapReplay.Retained stages visit mark m base (gridDestP Δ d t x G ω a b) idx point keep
  answer : BitVec 256 → _root_.Alias29.Digest.Answer
  line : ∀ n ≤ idx, D.line (r m) n = base + (n : Nonce)
  recFree : ∀ n ≤ idx, msg (D.line (r m) n) m ∉ (G ω a b).R.cells
  upperFree : ∀ n ≤ idx, msg (D.line (r m) n) m ∉ (G ω a b).U.cells
  support : ∀ n ≤ idx, decoded mark keep answer
    (s.selector ((D.line (r m) n,m),H (D.line (r m) n,m))) = H (D.line (r m) n,m)
  branch : Fin 4
  sig : Wire.Sig2752 branch
  entry : MachineState
  exit : MachineState
  stores : List (Nat × Nat)
  trace : Trace stores entry.mem
  cover : ∀ i < 180, Final stores i ((Wire.fields sig).getD i 0)
  encoded : Signer.PackValue.Encoded entry exit
  profile : entry.getMem 0x1900 = BitVec.ofNat 64 branch.val
  returned : evalWithAnswerFn (gridDestP Δ d t x G ω a b) (Pg .sign (key a b,m)) =
    some (readBuffer exit 80 2752)
  payload : s.payload (es.map (annotate (opening D r H))) m
    (some (D.line (r m) idx,answer (raw m base (gridDestP Δ d t x G ω a b) idx))) =
    some (Wire.pack sig)

variable (hd : (G ω a b).Δ = Δ ω) (hk : (G ω a b).sk = key a b)
  (layer : Δ ω = s.layer H (opening D r H)) (span : 2^25 ≤ D.T)

include hd hk layer span in
theorem evidence {es : History Sz} {m : Message} (w : Visit Δ d t x G ω a b s D r H es m)
    (rel : Empty × Coord → Bool) :
    Nonempty (Evidence (key a b) (gridDestP Δ d t x G ω a b) (gridServiceP Δ d ω) (x ω)
      s.sheet.desk.panel D r H es m rel) := by
  have bg := fun n hn => siteWord Δ d t x G ω s D r H layer a b hd hk
    (D.line (r m) n) m (w.recFree n hn) (w.upperFree n hn)
  have win := w.success.installed span w.retained.active
    (w.retained.off w.replay w.success) s.selector w.answer w.line bg w.support
  refine ⟨Point, Set Point, _, w.idx, win, w.branch, w.sig, w.entry, w.exit,
    w.trace.writers w.cover, w.encoded, w.profile, w.returned, ?_⟩
  rw [sitePayload]
  exact w.payload

include hd hk layer span in
theorem gridLastWriter (e : Tape Q) (tape : d ω = Panel.suffix e) (clean : s.Clean)
    (Keep : Prop) (Active : Nat → Prop)
    (physical : Keep → ¬ IGen (key a b) (gridServiceP Δ d ω) (t ω) (x ω) (Q-4) →
      (¬ ∃ j < Q-4, gridIEP Δ d t x G ω a b j) →
      ∀ i < Q-4, real Pg (key a b) (gridDestP Δ d t x G ω a b) (gridServiceP Δ d ω) (t ω) i =
        Run (gridServiceP Δ d ω) (t ω) (x ω) i → Active i →
        ∀ m k es rel, Run (gridServiceP Δ d ω) (t ω) (x ω) i = ((Raw.sign m k,es),rel) →
          Nonempty (Visit Δ d t x G ω a b s D r H es m)) :
    Keep → ¬ IGen (key a b) (gridServiceP Δ d ω) (t ω) (x ω) (Q-4) →
      (¬ ∃ j < Q-4, gridIEP Δ d t x G ω a b j) →
      ∀ i < Q-4, real Pg (key a b) (gridDestP Δ d t x G ω a b) (gridServiceP Δ d ω) (t ω) i =
        Run (gridServiceP Δ d ω) (t ω) (x ω) i →
        IsSign (gridServiceP Δ d ω) (t ω) (x ω) i → Active i →
        ¬ Diff Pg (key a b) (gridDestP Δ d t x G ω a b) (gridServiceP Δ d ω) (t ω) (x ω)
          (Run (gridServiceP Δ d ω) (t ω) (x ω) i) := by
  refine placed (siteService Δ d ω s D r H layer clean e tape)
    (t ω) (Q-4) Keep (gridIEP Δ d t x G ω a b) Active ?_
  intro keep free no i lt agree active m k es rel eq
  obtain ⟨w⟩ := physical keep free no i lt agree active m k es rel eq
  exact evidence Δ d t x G ω a b s D r H hd hk layer span w rel

#print axioms evidence
#print axioms gridLastWriter
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.LogStep
