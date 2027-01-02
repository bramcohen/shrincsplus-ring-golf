import Uniform2752NonceOpeningWinner
import Alias29Census

/-! # Accepted-mask exclusions and winning-place identification (`R.13.4.2`, census `4.5.7`)

Checklist leaf: **`R.13.4.2`** (`ReaderMaskAccepted2752.paidSplit_maskExcludes_and_live`).
Proves the three local lemmas feeding `TracedReceipt.tracedOf` and
`CatalogMatch.issuedAt_of_routed` after Catch C1 (`Signing.digest` filtering on `held r.accepted`):
* `place_eq_picked`: unconditionally identifies `x.p = w.place m z` on any paid `ScanB` visit
  at the winning salt index (zero open premises).
* `hlive_of_kept`: unconditionally discharges `OpeningWinner.opening_eq_issuedKey`'s `live`
  premise from `w.kept (w.place m z)` (zero open premises).
* `maskExcludes_of_stageFailure` and `maskExcludes_of_census`: discharge
  `OpeningWinner.MaskExcludes w accepted pair m` from stage-`f` failure membership in `¬ accepted` /
  `Alias29.Census.keep`. Note (audit D4): proving `hzero` (`paidSplit` failure → `inFailureSet`)
  waits on `carbon-2` §4 and is not claimed discharged here.
-/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open CappedWriter (Trial size programs)
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.LogCap (tailEntry answer saltAt)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages (visit)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid)
open _root_.Alias29.U2752.Signer.TopTokens (mark)
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.U2754.Digest (X)
open _root_.Alias29 (S0 S1 S2 S3)
open Short2755.Primary.RootGame.Alias29 (Census)
open Uniform2752.Digest (Place Mark pick)
open Uniform2752.Digest.Payment (held read_pick)
open Uniform2752.PhysSelect (addrEq)
open Uniform2752.GiveUp.Phys (selectPhys_some)
open Uniform2754.Calls.Digest (Stage)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option exponentiation.threshold 10000

namespace MaskAccepted

/-- Any paid `ScanB` visit at the winning salt index picks `w.place m z`.
Unconditional (zero open census premises). -/
theorem place_eq_picked (w : Trial Empty) (hpt : w.P = point2752)
    (pair : Node × Node) (m : Message) (z : Signature size)
    (x : Paid) (hsk : x.sk = w.sk) (hh : x.h = w.h) (hm : x.m = m)
    (hroots : x.roots = pair) (hr : x.r = Signer.IssueWire.wire.salt z) :
    x.p = w.place m z := by
  have hi : x.i < 2 ^ 25 := by
    have := x.scan.live.2
    omega
  have hsalt : saltAt (tailEntry w.sk m) w.h x.i = Signer.IssueWire.wire.salt z := by
    have hxr : saltAt x.entry x.h x.i = Signer.IssueWire.wire.salt z := hr
    unfold Paid.entry at hxr
    rw [hsk, hh, hm] at hxr
    exact hxr
  have ha : x.a = w.h (_root_.Alias29.U2752.Issued.SplitSalt.ask m
      (Signer.IssueWire.wire.salt z)) := by
    have hxa : x.a = answer x.entry x.h x.i := rfl
    unfold Paid.entry at hxa
    rw [hsk, hh, hm] at hxa
    rw [hxa, _root_.Alias29.U2752.LogCap.answer_eq_ask w.sk m w.h x.i hi, hsalt]
  have hp : pick (mark pair) (w.h (_root_.Alias29.U2752.Issued.SplitSalt.ask m
      (Signer.IssueWire.wire.salt z))) = some x.p := by
    have hsel := (selectPhys_some x.selected).1
    rw [hroots, ha] at hsel
    exact hsel
  unfold Trial.place
  have ph : w.P.h = 197 := by rw [hpt]; rfl
  have pt : w.P.T = 75723 := by rw [hpt]; rfl
  exact (read_pick ph pt hp).symm

/-- Uniqueness of `pick` at the winning salt index discharges `OpeningWinner.opening_eq_issuedKey`'s
`live` premise from `w.kept (w.place m z)`. Unconditional (zero open census premises). -/
theorem hlive_of_kept (w : Trial Empty) (hpt : w.P = point2752)
    (pair : Node × Node) (m : Message) (z : Signature size) (u : ℕ) (hu : u < 2 ^ 25)
    (hs : Signer.IssueWire.wire.salt z = saltAt (tailEntry w.sk m) w.h u)
    (kept : w.kept (w.place m z)) :
    ∀ p : Place, pick (mark pair) (answer (tailEntry w.sk m) w.h u) = some p → held w.kept p := by
  intro p hp
  have ha : answer (tailEntry w.sk m) w.h u =
      w.h (_root_.Alias29.U2752.Issued.SplitSalt.ask m (Signer.IssueWire.wire.salt z)) := by
    rw [_root_.Alias29.U2752.LogCap.answer_eq_ask w.sk m w.h u hu, ← hs]
  rw [ha] at hp
  have ph : w.P.h = 197 := by rw [hpt]; rfl
  have pt : w.P.T = 75723 := by rw [hpt]; rfl
  have heq : w.place m z = p := read_pick ph pt hp
  rw [← heq]
  exact decide_eq_true kept

/-- Stage-`f` failure projection (`4.5.7` / `8.2.7.5.2.5`) discharges `OpeningWinner.MaskExcludes`.
Premise `hstage` is owned by Census row `4.5.7` / `8.2.7.5.2.5`. -/
theorem maskExcludes_of_stageFailure (w : Trial Empty) (accepted : P → Prop)
    (pair : Node × Node) (m : Message)
    (hstage : ∀ u p f, pick (mark pair) (answer (tailEntry w.sk m) w.h u) = some p →
      evalWithAnswerFn w.h (visit w.sk m (saltAt (tailEntry w.sk m) w.h u)
        (answer (tailEntry w.sk m) w.h u) p) = Sum.inl f →
      ∀ v, addrEq f v p → ¬ accepted v) :
    OpeningWinner.MaskExcludes w accepted pair m := by
  intro u p f hp hfail v had
  apply decide_eq_false
  intro hv
  exact hstage u p f hp hfail v had (of_decide_eq_true hv)

/-- Stage-`f` membership in the four failure sets `(a, b, c, d)` of `Alias29.Census.keep`. -/
def inFailureSet (a : Finset (S0 X)) (b : Finset (S1 X))
    (c : Finset (S2 X)) (d : Finset S3) : Stage → Place → Prop
  | .third, p => p.2.2.2 ∈ d
  | .second, p => p.2.2 ∈ c
  | .first, p => p.2 ∈ b
  | .owner, p => p ∈ a

/-- `Alias29.Census.keep` excludes every place `v` sharing a failing stage-`f` address with `p`.
Premise `hzero` (mapping a paid `visit` failure at stage `f` to `inFailureSet`) is owned by
Census row `4.5.7` / `8.2.7.5.2.5`. -/
theorem maskExcludes_of_census (w : Trial Empty)
    (a : Finset (S0 X)) (b : Finset (S1 X)) (c : Finset (S2 X)) (d : Finset S3)
    (pair : Node × Node) (m : Message)
    (hzero : ∀ u p f, pick (mark pair) (answer (tailEntry w.sk m) w.h u) = some p →
      evalWithAnswerFn w.h (visit w.sk m (saltAt (tailEntry w.sk m) w.h u)
        (answer (tailEntry w.sk m) w.h u) p) = Sum.inl f →
      inFailureSet a b c d f p) :
    OpeningWinner.MaskExcludes w (fun q => q ∈ Census.keep a b c d) pair m := by
  refine maskExcludes_of_stageFailure w (fun q => q ∈ Census.keep a b c d) pair m ?_
  intro u p f hp hfail v had hv
  have hz := hzero u p f hp hfail
  have hmem := (Finset.mem_filter.mp hv).2
  cases f with
  | third =>
    have h3 : v.2.2.2 ∈ d := by rw [show v.2.2.2 = p.2.2.2 from had]; exact hz
    exact hmem (.inr (.inr (.inr h3)))
  | second =>
    have h2 : v.2.2 ∈ c := by rw [show v.2.2 = p.2.2 from had]; exact hz
    exact hmem (.inr (.inr (.inl h2)))
  | first =>
    have h1 : v.2 ∈ b := by rw [show v.2 = p.2 from had]; exact hz
    exact hmem (.inr (.inl h1))
  | owner =>
    have h0 : v ∈ a := by rw [show v = p from had]; exact hz
    exact hmem (.inl h0)

#print axioms place_eq_picked
#print axioms hlive_of_kept
#print axioms maskExcludes_of_stageFailure
#print axioms maskExcludes_of_census
end MaskAccepted
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
