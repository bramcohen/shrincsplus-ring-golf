import SignLogReaderOpening2752
import SignLogReaderFields2752
import SignLogReaderStep2752
import SignLogImage2752

/-! A joint physical witness for the actual sign and the issued ticket.
See SignLogReaderJoint2752 §§1–3. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.LogStep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open _root_.Alias29.Contest
open _root_.Alias29.U2752
open _root_.Alias29.U2752.SignerLog.Reader (Scan Winner Writers)
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (Dig Starts DigTab opening frame)
open ReaderService
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
attribute [local irreducible] frame

local notation "S₉" => SignerLog.sub.sizes
local notation "pg₉" => machinePrograms SignerLog.sub
variable {K : Type} {q : Nat} (sk : SecretKey) (h : Hash)
  (p : Service S₉ (K × Coord)) (x : K × Coord → Label)
  (P : Panel S₉ K) (d : Dig) (r : Starts) (H : DigTab)
  (es : History S₉) (m : Message) (rel : K × Coord → Bool)

structure Evidence where
  Place : Type
  Address : Type
  scan : Scan Place Address
  idx : Nat
  win : Winner scan d r H m idx
  branch : Fin 4
  sig : Wire.Sig2752 branch
  entry : MachineState
  exit : MachineState
  written : Writers entry.mem sig
  encoded : Signer.PackValue.Encoded entry exit
  profile : entry.getMem 0x1900 = BitVec.ofNat 64 branch.val
  result : evalWithAnswerFn h (pg₉ .sign (sk,m)) = some (readBuffer exit 80 2752)
  output : P.payload (es.map (ReaderService.record (opening d r H))) m (currentView p x es m rel)
    (some (d.line (r m) idx,scan.answer idx)) = some (Wire.pack sig)

variable {sk h p x P d r H es m rel} {e : Tape q}
  (hp : (P.schemaAt H (opening d r H)).service (Panel.suffix e) = p)
  (w : Evidence sk h p x P d r H es m rel)

include hp w in
theorem reply : p.sign es m (currentView p x es m rel) = some (Wire.pack w.sig) := by
  refine (congrArg (fun a => a.sign es m (currentView p x es m rel)) hp.symm).trans ?_
  exact (congrArg (P.payload (es.map (ReaderService.record (opening d r H))) m
    (currentView p x es m rel)) w.win.lookup).trans w.output

include hp w in
theorem joint (t : Raw S₉ Bool) (k : Option (Signature S₉) → Raw S₉ Bool) :
    decode (sz := S₉) (((P.channels e).responding frame H (opening d r H)).sign
      (history (opening d r H) P.back es) m (currentView p x es m rel)) =
      (some (d.line (r m) w.idx,w.scan.answer w.idx), some (Wire.pack w.sig)) ∧
    ¬ Diff pg₉ sk h p t x ((Raw.sign m k,es),rel) := by
  constructor
  · rw [issued p x P H (opening d r H) e hp]
    exact Prod.ext w.win.lookup (reply hp w)
  · apply (sign_step pg₉ sk h p t x m k es rel).mpr
    rw [reply hp w, w.result, w.written.wire w.encoded w.profile]

include hp in
theorem lastWriter (t : Raw S₉ Bool) (i : Nat)
    (sign : ∃ m k es rel, Run p t x i = ((Raw.sign m k,es),rel))
    (supply : ∀ m k es rel, Run p t x i = ((Raw.sign m k,es),rel) →
      Nonempty (Evidence sk h p x P d r H es m rel)) :
    ¬ Diff pg₉ sk h p t x (Run p t x i) := by
  obtain ⟨m,k,es,rel,eq⟩ := sign
  obtain ⟨a⟩ := supply m k es rel eq
  rw [eq]
  exact (joint hp a t k).2

/- Retain exactly the guards of the placed sign branch. The physical
supplier sees the synchronized prefix and the current sign state. -/
include hp in
theorem placed (t : Raw S₉ Bool) (N : Nat) (Keep : Prop) (E Active : Nat → Prop)
    (supply : Keep → ¬ IGen sk p t x N → (¬ ∃ j < N, E j) →
      ∀ i < N, real pg₉ sk h p t i = Run p t x i → Active i →
        ∀ m k es rel, Run p t x i = ((Raw.sign m k,es),rel) →
          Nonempty (Evidence sk h p x P d r H es m rel)) :
    Keep → ¬ IGen sk p t x N → (¬ ∃ j < N, E j) →
      ∀ i < N, real pg₉ sk h p t i = Run p t x i →
        (∃ m k es rel, Run p t x i = ((Raw.sign m k,es),rel)) → Active i →
          ¬ Diff pg₉ sk h p t x (Run p t x i) := by
  intro keep free clean i lt agree sign active
  exact lastWriter hp t i sign (supply keep free clean i lt agree active)

#print axioms placed
#print axioms reply
#print axioms joint
#print axioms lastWriter
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.LogStep
