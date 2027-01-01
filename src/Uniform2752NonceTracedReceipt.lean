import Uniform2752NonceReturnFields
import Uniform2752NonceOpeningWinner

/-! Traced receipts (`Receipt.Traced`, `tracedOf`) and `ProducedAgreement` replacing
untraced `HeadAgreement` (`5.7.4.7.1.8`, `5.7.4.12`).
See ReturnAgreement2752.md §2.2 (F3), §3.2 Premise 2, and §4.1. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open CappedWriter (Trial size programs)
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.LogCap (tailEntry saltAt answer)
open _root_.Alias29.U2752.LogCap.BootProof (physicalBootGoal topAgreement)
open _root_.Alias29.U2752.SignerLog.CapIssue (Arrived)
open _root_.Alias29.U2752.SignerLog.CapIssue.Writer (from_result)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
  (Paid ReturnedOffer Front Launch Held Retained KeptHead)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (RingCut result)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open _root_.Alias29.U2752.SignerLog.Reader (Plan)
open _root_.Alias29.U2752.Top (root scanFull)
open ReaderService (TicketRow)
open TicketRow (Key)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000

namespace ReturnChoice.Source
variable {V : Type} {D : Finset Query} {s : Source V} {w v : Trial Empty}
    {m n : Message} {q : Key} {z y : Signature size}

/-- A receipt is `Traced` when its embedded `Launch`, `RingCut` (`ht2`/`ht1`/`ht0`
`Payment.Search` completions), `Front`, and `AtSelection` witness the actual
`ReturnedOffer` path rather than an existentially unconstrained `Prior` (fixing F3). -/
def Receipt.Traced (l : Receipt) : Prop :=
  RingCut l.x l.d l.mid l.u ∧
  Front l.x l.d l.mid (result l.x .ht0).2.2 l.u l.z₀ l.a l.b ∧
  ∃ n₁ n₂,
    Prefix _root_.Alias29.U2752.SignerLog.image l.x.h ownerStop l.z₀ l.v n₁ ∧
    Prefix _root_.Alias29.U2752.SignerLog.image l.x.h ownerStop l.v l.i n₂ ∧
    _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.AtSelection l.x l.v l.i

/-- Construct a `Traced` receipt directly from a reached signing output using
`OpeningWinner.scanWinner` (no retired `ReturnSalts`). -/
theorem tracedOf {accepted : P → Prop} (fit : s.Fits D w)
    (out : evalWithAnswerFn w.h (programs .sign (w.sk, m)) = some z)
    (excl : OpeningWinner.MaskExcludes w accepted s.pair m)
    (hplace : ∀ x : Paid, x.sk = w.sk → x.h = w.h → x.m = m → x.roots = s.pair →
      x.r = Signer.IssueWire.wire.salt z → x.p = w.place m z) :
    ∃ l : Receipt, l.At s w m (issuedKey w m z) z ∧ l.Traced := by
  have top : evalWithAnswerFn w.h (root scanFull w.sk) = some s.pair := fit.2.2.2.1
  obtain ⟨T, tree, _, s0, run, halt, buf, arr, ready⟩ := from_result physicalBootGoal out
  obtain ⟨_, boot⟩ := (topAgreement w.sk m w.h s.pair top).returned
  obtain ⟨u, xp, pv, pi, hu, hsk, hh, hm, hroots, hidx, here, offer, hs, _, _⟩ :=
    OpeningWinner.scanWinner w accepted s.pair m excl top boot run halt buf (2 ^ 25) rfl arr
      (LogCap.BootProof.scanOfReady ready) Plan.start
  obtain ⟨d, mid, u0, z0, a, b, launch, cut, front, n1, n2, pre1, pre2, sel⟩ := offer
  obtain ⟨d', mid', y', u', z0', a', b', launch', front', ready', right', _, _, held',
    roots', reads', chosen'⟩ := sel
  -- Use `offer.keptHead` on the same `(pv, pi)` together with the traced `RingCut`:
  have offer' : ReturnedOffer xp pv pi :=
    ⟨d, mid, u0, z0, a, b, launch, cut, front, n1, n2, pre1, pre2, sel⟩
  obtain ⟨d1, mid1, u1, z1, a1, b1, right1, y1, r1, head1, front1, launch1, held1⟩ := offer'.keptHead
  have path : Arrived xp.entry xp.h T := by
    unfold Paid.entry
    rw [hsk, hh, hm]
    exact run
  have bytes := head1.buffer front1 launch1 held1 xp.rootWords path halt (here.trans offer'.arrived)
  have hr : xp.r = Signer.IssueWire.wire.salt z := by
    change saltAt xp.entry xp.h xp.i = Signer.IssueWire.wire.salt z
    unfold Paid.entry
    rw [hsk, hh, hm, hidx, hs]
  have hw : xp.a.toFin = (w.h (_root_.Alias29.U2752.Issued.SplitSalt.ask m
      (Signer.IssueWire.wire.salt z))).toFin := by
    change (answer xp.entry xp.h xp.i).toFin = _
    unfold Paid.entry
    rw [hsk, hh, hm, hidx]
    -- `answer (tailEntry w.sk m) w.h u = w.h (ask m (saltAt ... u))`
    have hq := _root_.Alias29.U2752.LogCap.answer_eq_ask w.sk m w.h u hu
    rw [hq, ← hs]
  -- Package the receipt using the traced `(d, mid, u0, z0, a, b)` from `offer`:
  obtain ⟨r0, head0⟩ := front.keptHead launch
    (by exact (by obtain ⟨_, _, _, _, _, _, _, _, _, rdy, _, _, _, _, _, _, _⟩ := sel; exact rdy))
    held' roots' reads' chosen'.done chosen'.hit
  have bytes0 := head0.buffer front launch held' xp.rootWords path halt (here.trans offer'.arrived)
  let l : Receipt :=
    ⟨xp, d, mid, u0, z0, a, b, pv, pi, right', (result xp .ht0).2.2,
     r0, here, offer', head0, front, launch, held'⟩
  refine ⟨l, ⟨hsk, hh, hm, hroots, hplace xp hsk hh hm hroots hr, hr, hw,
    bytes0.trans (congrArg some buf)⟩, ⟨cut, front, n1, n2, pre1, pre2, sel⟩⟩

/-- Traced-only replacement for `HeadAgreement` (`5.7.4.12`, fixing F3). -/
def ProducedAgreement (s : Source V) (D : Finset Query) : Prop :=
  ∀ (w v : Trial Empty), s.Fits D w → s.Fits D v →
    ∀ m n z y, evalWithAnswerFn w.h (programs .sign (w.sk, m)) = some z →
      w.kept (w.place m z) → evalWithAnswerFn v.h (programs .sign (v.sk, n)) = some y →
      v.kept (v.place n y) → ∀ q, q = issuedKey w m z → q = issuedKey v n y →
      ∀ l r : Receipt, l.At s w m q z → r.At s v n q y →
        l.Traced → r.Traced → l.Shared r → l.Fields r

theorem bytesOfTraced (ok : ProducedAgreement s D)
    (fitW : s.Fits D w) (fitV : s.Fits D v)
    (outW : evalWithAnswerFn w.h (programs .sign (w.sk, m)) = some z) (keptW : w.kept (w.place m z))
    (outV : evalWithAnswerFn v.h (programs .sign (v.sk, n)) = some y) (keptV : v.kept (v.place n y))
    (eqW : q = issuedKey w m z) (eqV : q = issuedKey v n y)
    {l r : Receipt} (al : l.At s w m q z) (br : r.At s v n q y)
    (tl : l.Traced) (tr : r.Traced) : z = y := by
  have common := al.shared br
  exact common.sameBytes
    (ok w v fitW fitV m n z y outW keptW outV keptV q eqW eqV l r al br tl tr common)
    al.bytes br.bytes

#print axioms Receipt.Traced
#print axioms ProducedAgreement
#print axioms bytesOfTraced
end ReturnChoice.Source
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
