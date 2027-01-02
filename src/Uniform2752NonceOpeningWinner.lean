import ReaderInstalledIssued2752
import ReaderWriterMiss2752
import Uniform2752NonceReturnPack

/-! Premise 1 of `Signing.IssuedAt`: strengthened `paidSplit` failure exclusions +
`Past.winner` + `from_offer` + `Match.cells` → `opening = some (issuedKey w m z)`
(`1.1.1.13.4.8.3.1`, `4.5.7.2–5`, `5.6.4.2`). No cross-trial `Salts` or `ShotTransfer`.
See ReturnAgreement2752.md §3.2 Premise 1 and §4.1. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open CappedWriter (Trial size programs PanelData)
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.Alias29.External.Projection (msg opening)
open Short2755.Primary.RootGame.Alias29.External (config)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.LogCap (tailEntry answer saltAt)
open _root_.Alias29.U2752.LogCap.BootProof (physicalBootGoal topAgreement)
open _root_.Alias29.U2752.SignerLog.CapIssue (Arrived dispatch_banked)
open _root_.Alias29.U2752.SignerLog.CapIssue.Writer (from_offer from_result live_cut)
open _root_.Alias29.U2752.SignerLog.History (im)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages (visit)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
  (Paid ScanB paidSplit ReturnedOffer)
open _root_.Alias29.U2752.Signer.TopTokens (mark)
open _root_.Alias29.U2752.Top (root scanFull)
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.U2752.SignerLog.Reader (Plan Winner)
open Uniform2752.Digest (Place Mark pick)
open Uniform2752.Digest.Payment (held)
open Uniform2752.PhysSelect (addrEq)
open Uniform2752.GiveUp.Phys (selectPhys selectPhys_some)
open Uniform2752.Loop (History)
open Uniform2754.Calls.Digest (Stage)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000

namespace OpeningWinner
variable {V Ω : Type} {N : ℕ} {D : Finset Query} {B : Draw Ω Empty V N D}
    {ω : {o // B.usable o}} {i j : Half} {w : Trial Empty} {S : Loc → BitVec 256}
    {r : Signing} {d : Menu V} {h : Hash}

/-- Mask-plan exclusion along a reached signing execution: any paid visit failing at stage `f`
excludes all addresses sharing `(f, p)` from `held accepted`. -/
def MaskExcludes (w : Trial Empty) (accepted : P → Prop) (pair : Node × Node) (m : Message) : Prop :=
  ∀ (u : ℕ) (p : Place) (f : Stage),
    pick (mark pair) (answer (tailEntry w.sk m) w.h u) = some p →
    evalWithAnswerFn w.h
      (visit w.sk m (saltAt (tailEntry w.sk m) w.h u)
        (answer (tailEntry w.sk m) w.h u) p) = Sum.inl f →
    ∀ v, addrEq f v p → decide (held accepted v) = false

/-- Build the `Reader.Plan` for `(w, accepted, pair, m)` from `MaskExcludes`. -/
def reachedPlan (w : Trial Empty) (accepted : P → Prop) (pair : Node × Node) (m : Message)
    (excl : MaskExcludes w accepted pair m) : Plan where
  mark := mark pair
  word u := answer (tailEntry w.sk m) w.h u
  retained p := decide (held accepted p)
  failed u f :=
    ∃ p, pick (mark pair) (answer (tailEntry w.sk m) w.h u) = some p ∧
      evalWithAnswerFn w.h
        (visit w.sk m (saltAt (tailEntry w.sk m) w.h u)
          (answer (tailEntry w.sk m) w.h u) p) = Sum.inl f
  excludes u p f hp hfail v had := by
    obtain ⟨p', hp', hbad⟩ := hfail
    have heq : p' = p := Option.some.inj (hp'.symm.trans hp)
    subst heq
    exact excl u p f hp hbad v had

/-- Walk `ScanB` along the reached prefix to the winning `ReturnedOffer`, carrying
`Plan.Past` across every skipped index (`Past.skip`) and failed paid visit (`Past.retry`). -/
theorem scanWinner (w : Trial Empty) (accepted : P → Prop) (pair : Node × Node) (m : Message)
    (excl : MaskExcludes w accepted pair m)
    {tree T : MachineState} {z : Signature size}
    (top : evalWithAnswerFn w.h (root scanFull w.sk) = some pair)
    (boot : LogCap.BootProof.Returned w.sk m w.h pair tree)
    (run : Arrived (tailEntry w.sk m) w.h T) (halt : Issued.Halt im T)
    (buf : ShrincsGolf.readOutput SignerLog.sub.sizes SignerLog.sub.layout .sign T = z)
    (fuel : ℕ) {idx cnt : ℕ} {fs : History P} {s : MachineState}
    (bound : idx + fuel = 2 ^ 25) (arr : Arrived (tailEntry w.sk m) w.h s)
    (scan : ScanB (tailEntry w.sk m) tree w.h (mark pair) fs idx cnt s)
    (past : (reachedPlan w accepted pair m excl).Past idx cnt fs) :
    ∃ (u : ℕ) (x : Paid) (v t : MachineState),
      u < 2 ^ 25 ∧
      x.sk = w.sk ∧ x.h = w.h ∧ x.m = m ∧ x.roots = pair ∧ x.i = u ∧
      Arrived (tailEntry w.sk m) w.h x.t ∧
      ReturnedOffer x v t ∧
      Signer.IssueWire.wire.salt z = saltAt (tailEntry w.sk m) w.h u ∧
      selectPhys (mark pair) x.fs (answer (tailEntry w.sk m) w.h u) = some x.p ∧
      (reachedPlan w accepted pair m excl).Past u x.j x.fs := by
  induction fuel generalizing idx cnt fs s with
  | zero =>
    have live := scan.1.live.2
    omega
  | succ n ih =>
    have hi : idx < 2 ^ 25 := by omega
    obtain ⟨_, _, u, step, _, route⟩ := dispatch_banked scan
    have here := arr.scan scan.1 step
    rcases route with ⟨miss, cut⟩ | ⟨p, sel, pay⟩
    · exact ih (by omega) here (live_cut here run halt cut) (past.skip miss)
    change selectPhys (mark pair) fs (answer (tailEntry w.sk m) w.h idx) = some p at sel
    obtain ⟨_, _, start, front⟩ := boot.arrivedBank top
    let x : Paid := ⟨w.sk, m, w.h, pair, tree, fs, idx, cnt, s, u, p,
      top, boot, front, start, scan.1, sel, pay⟩
    rcases paidSplit x scan.2 with ⟨row, t, failed, bad⟩ | ⟨v, t, out⟩
    · obtain ⟨path, back, zero, bank, _⟩ := failed
      obtain ⟨e, again, cut⟩ := back.zero_banked LogCap.installed bank zero
      have atE := (here.trans path).trans again
      have next := live_cut atE run halt cut
      have hfail : (reachedPlan w accepted pair m excl).failed idx (SignerLog.Scan.failedStage row) :=
        ⟨p, (selectPhys_some sel).1, bad⟩
      exact ih (idx := idx + 1) (by omega) atE next (past.retry sel hfail)
    · have atI := here.trans out.arrived
      obtain ⟨_, _, _, _, hs⟩ := from_offer run halt atI out.offer
      rw [buf] at hs
      exact ⟨idx, x, v, t, hi, rfl, rfl, rfl, rfl, rfl, here, out, hs.symm, sel, past⟩

/-- Premise 1 of `Signing.IssuedAt`: `opening = some (issuedKey w m z)` on `selector = none`. -/
theorem opening_eq_issuedKey (x : r.Match d h w B ω i j S) (off : r.selector = none)
    (hsub : ∀ q, w.kept q → r.accepted q)
    {m : Message} {z : Signature size}
    (top : evalWithAnswerFn w.h (root scanFull w.sk) = some r.pair)
    (out : evalWithAnswerFn w.h (programs .sign (w.sk, m)) = some z)
    (excl : MaskExcludes w r.accepted r.pair m)
    (live : ∀ (p : Place), pick (mark r.pair) (answer (tailEntry w.sk m) w.h
      (Classical.choose (show ∃ u : ℕ, u < 2 ^ 25 ∧
        Signer.IssueWire.wire.salt z = saltAt (tailEntry w.sk m) w.h u by
        obtain ⟨T, tree, _, s, run, halt, buf, arr, ready⟩ := from_result physicalBootGoal out
        obtain ⟨_, boot⟩ := (topAgreement w.sk m w.h r.pair top).returned
        obtain ⟨u, _, _, _, hu, _, _, _, _, _, _, _, hs, _, _⟩ :=
          scanWinner w r.accepted r.pair m excl top boot run halt buf (2 ^ 25) rfl arr
            (LogCap.BootProof.scanOfReady ready) Plan.start
        exact ⟨u, hu, hs⟩))) = some p → held w.kept p) :
    opening (config r.game) (starts r.salt) (r.digest d h) m = some (issuedKey w m z) := by
  obtain ⟨T, tree, _, s, run, halt, buf, arr, ready⟩ := from_result physicalBootGoal out
  obtain ⟨_, boot⟩ := (topAgreement w.sk m w.h r.pair top).returned
  obtain ⟨u, xp, v, t, hu, hsk, hh, hm, hroots, hidx, _, _, hs, sel, past⟩ :=
    scanWinner w r.accepted r.pair m excl top boot run halt buf (2 ^ 25) rfl arr
      (LogCap.BootProof.scanOfReady ready) Plan.start
  have hcells : ∀ k ≤ u, (r.digest d h) ((config r.game).line (starts r.salt m) k, m) =
      (reachedPlan w r.accepted r.pair m excl).scan.cell k := by
    intro k hk
    have hk25 : k < 2 ^ 25 := lt_of_le_of_lt hk hu
    have hc := x.cells off m k hk25
    exact hc
  have hline : (config r.game).line (starts r.salt m) u = Signer.IssueWire.wire.salt z := by
    have hl := (x.panel off).line m u
    change (config r.game).line (starts r.salt m) u = saltAt (tailEntry w.sk m) w.h u at hl
    exact hl.trans hs.symm
  have hlive : (reachedPlan w r.accepted r.pair m excl).retained xp.p = true := by
    have hp := (selectPhys_some sel).1
    have hkept : held w.kept xp.p := by
      -- `xp.p` is the picked place at `u`, where `saltAt u = salt z`; uniqueness of `u < 2^25`
      -- matches `Classical.choose` above:
      have hspec := Classical.choose_spec (show ∃ u' : ℕ, u' < 2 ^ 25 ∧
        Signer.IssueWire.wire.salt z = saltAt (tailEntry w.sk m) w.h u' from ⟨u, hu, hs⟩)
      have hueq : u = Classical.choose (show ∃ u' : ℕ, u' < 2 ^ 25 ∧
        Signer.IssueWire.wire.salt z = saltAt (tailEntry w.sk m) w.h u' from ⟨u, hu, hs⟩) := by
        have hsalt : saltAt (tailEntry w.sk m) w.h u =
            saltAt (tailEntry w.sk m) w.h (Classical.choose _) := hs.symm.trans hspec.2
        have hadd : (u : SaltWire.Salt) = (Classical.choose _ : SaltWire.Salt) :=
          add_left_cancel hsalt
        have hval := congrArg ZMod.val hadd
        rw [ZMod.val_natCast_of_lt (lt_trans hu (by decide)),
          ZMod.val_natCast_of_lt (lt_trans hspec.1 (by decide))] at hval
        exact hval
      rw [hueq] at hp
      exact live xp.p hp
    exact decide_eq_true (hsub _ hkept)
  have hbound : u < (config r.game).T := lt_of_lt_of_le hu (x.panel off).room
  have hwin : Winner (reachedPlan w r.accepted r.pair m excl).scan (config r.game) (starts r.salt)
      (r.digest d h) m u :=
    past.winner sel hlive (config r.game) (starts r.salt) (r.digest d h) m hbound hcells
  have hlook := hwin.lookup
  rw [hline] at hlook
  have hans : (reachedPlan w r.accepted r.pair m excl).scan.answer u =
      (w.h (_root_.Alias29.U2752.Issued.SplitSalt.ask m (Signer.IssueWire.wire.salt z))).toFin := by
    change (answer (tailEntry w.sk m) w.h u).toFin = _
    have hfr := (x.panel off).frame m u hu
    change _ = (w.h (_root_.Alias29.U2752.Issued.SplitSalt.ask m
      (Signer.IssueWire.wire.salt z))).toFin
    rw [← hs]
    exact congrArg BitVec.toFin (congrArg w.h hfr.symm)
  rw [hans] at hlook
  exact hlook

#print axioms reachedPlan
#print axioms scanWinner
#print axioms opening_eq_issuedKey
end OpeningWinner
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
