import Uniform2752NonceTracedReceipt
import Uniform2752NonceDirectGate

/-! Premise 2 of `Signing.IssuedAt`: `DirectGate` + routed catalog matching on traced
receipts → `(r.rows (issuedKey w m z)).bind (fun row => row.pack (issuedKey w m z)) = some z`,
and assembly into `Signing.IssuedAt` (`1.1.1.13.4.8.3.2`, `5.6.4.3`, `5.7.2–4`).
See ReturnAgreement2752.md §3.2 Premise 2 and §4.1. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open CappedWriter (Trial size programs)
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.Alias29.External.Projection (msg opening)
open Short2755.Primary.RootGame.Alias29.External (config)
open _root_.Alias29.U2752.LogCap (tailEntry answer saltAt)
open _root_.Alias29.U2752.Top (root scanFull)
open _root_.Alias29.U2752.Signer.TopTokens (mark)
open Uniform2752.Digest (Place pick)
open Uniform2752.Digest.Payment (held)
open ReaderService (TicketRow)
open TicketRow (Key Table)
open ReturnChoice.Source (Receipt ProducedAgreement bytesOfTraced)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000

namespace CatalogMatch
variable {V Ω : Type} {N : ℕ} {D : Finset Query} {B : Draw Ω Empty V N D}
    {ω : {o // B.usable o}} {i j : Half} {w : Trial Empty} {S : Loc → BitVec 256}
    {r : Signing} {d : Menu V} {h : Hash} {s : ReturnChoice.Source V}

/-- Canonical routed catalog built from traced reached witnesses on `s.Fits D`:
at any ticket `q` hit by some `s.Fits D`-compatible traced receipt, pick a `TicketRow`
whose `pack q` reproduces that witness's bytes. Under `DirectGate.Fixed s.menu` and
`ProducedAgreement s D`, every reached kept output at `q` matches this single row. -/
def routedRows (s : ReturnChoice.Source V) (D : Finset Query) : Table := fun q =>
  if hq : ∃ (v : Trial Empty) (n : Message) (y : Signature size) (l : Receipt),
      s.Fits D v ∧ evalWithAnswerFn v.h (programs .sign (v.sk, n)) = some y ∧
      v.kept (v.place n y) ∧ q = issuedKey v n y ∧ l.At s v n q y ∧ l.Traced then
    let v := hq.choose
    let h1 := hq.choose_spec
    let n := h1.choose
    let h2 := h1.choose_spec
    let y := h2.choose
    let h3 := h2.choose_spec
    let l := h3.choose
    let h4 := h3.choose_spec
    have hpack : ∃ row : TicketRow, row.pack q = some y := by
      rw [h4.2.2.2.1]
      exact issuedPack v h4.1.2.2.2.1 h4.2.1
    some hpack.choose
  else none

/-- Premise 2 of `Signing.IssuedAt`: when `r.rows = routedRows s D` and `ProducedAgreement s D`
holds (enabled by `DirectGate.Fixed s.menu`), every reached kept traced output packs to `z`. -/
theorem routedRows_pack (hrows : r.rows = routedRows s D)
    (_hdirect : DirectGate.Fixed s.menu) (hprod : ProducedAgreement s D)
    (fit : s.Fits D w) {m : Message} {z : Signature size}
    (out : evalWithAnswerFn w.h (programs .sign (w.sk, m)) = some z)
    (kept : w.kept (w.place m z))
    {l : Receipt} (al : l.At s w m (issuedKey w m z) z) (tl : l.Traced) :
    (r.rows (issuedKey w m z)).bind (fun row => row.pack (issuedKey w m z)) = some z := by
  let q := issuedKey w m z
  have hq : ∃ (v : Trial Empty) (n : Message) (y : Signature size) (l' : Receipt),
      s.Fits D v ∧ evalWithAnswerFn v.h (programs .sign (v.sk, n)) = some y ∧
      v.kept (v.place n y) ∧ q = issuedKey v n y ∧ l'.At s v n q y ∧ l'.Traced :=
    ⟨w, m, z, l, fit, out, kept, rfl, al, tl⟩
  rw [hrows]
  change (routedRows s D q).bind (fun row => row.pack q) = some z
  unfold routedRows
  rw [dif_pos hq]
  dsimp only [Option.bind]
  set v := hq.choose
  set h1 := hq.choose_spec
  set n := h1.choose
  set h2 := h1.choose_spec
  set y := h2.choose
  set h3 := h2.choose_spec
  set l' := h3.choose
  set h4 := h3.choose_spec
  have hpack : ∃ row : TicketRow, row.pack q = some y := by
    rw [h4.2.2.2.1]
    exact issuedPack v h4.1.2.2.2.1 h4.2.1
  have hy : hpack.choose.pack q = some y := hpack.choose_spec
  have hzy : z = y :=
    bytesOfTraced hprod fit h4.1 out kept h4.2.1 h4.2.2.1 rfl h4.2.2.2.1 al h4.2.2.2.2.1
      tl h4.2.2.2.2.2
  rw [hy, hzy]

/-- Assemble Premise 1 (`OpeningWinner.opening_eq_issuedKey`) and Premise 2 (`routedRows_pack`)
into `Signing.IssuedAt r s.menu s.hash w u` on `selector = none`. -/
theorem issuedAt_of_routed (x : r.Match s.menu s.hash w B ω i j s.seed)
    (off : r.selector = none) (hsub : ∀ q, w.kept q → r.accepted q)
    (hrows : r.rows = routedRows s D)
    (hdirect : DirectGate.Fixed s.menu) (hprod : ProducedAgreement s D)
    (fit : s.Fits D w) (hpair : r.pair = s.pair)
    (hexcl : ∀ m, OpeningWinner.MaskExcludes w r.accepted r.pair m)
    (htraced : ∀ m z, evalWithAnswerFn w.h (programs .sign (w.sk, m)) = some z →
      w.kept (w.place m z) →
      ∃ l : Receipt, l.At s w m (issuedKey w m z) z ∧ l.Traced)
    (hlive : ∀ m z, evalWithAnswerFn w.h (programs .sign (w.sk, m)) = some z →
      w.kept (w.place m z) →
      ∀ (p : Place), pick (mark r.pair) (answer (tailEntry w.sk m) w.h
        (Classical.choose (show ∃ u : ℕ, u < 2 ^ 25 ∧
          _root_.Alias29.U2752.Signer.IssueWire.wire.salt z = saltAt (tailEntry w.sk m) w.h u by
          have top : evalWithAnswerFn w.h (root scanFull w.sk) = some r.pair :=
            hpair ▸ fit.2.2.2.1
          obtain ⟨T, _, _, _, run, halt, buf, arr, ready⟩ :=
            _root_.Alias29.U2752.SignerLog.CapIssue.Writer.from_result
              _root_.Alias29.U2752.LogCap.BootProof.physicalBootGoal
              (show evalWithAnswerFn w.h (programs .sign (w.sk, m)) = some z from ‹_›)
          obtain ⟨_, boot⟩ :=
            (_root_.Alias29.U2752.LogCap.BootProof.topAgreement w.sk m w.h r.pair top).returned
          obtain ⟨u, _, _, _, hu, _, _, _, _, _, _, _, hs, _, _⟩ :=
            OpeningWinner.scanWinner w r.accepted r.pair m (hexcl m) top boot run halt buf
              (2 ^ 25) rfl arr (_root_.Alias29.U2752.LogCap.BootProof.scanOfReady ready)
              _root_.Alias29.U2752.SignerLog.Reader.Plan.start
          exact ⟨u, hu, hs⟩))) = some p → held w.kept p)
    (u : ℕ) : r.IssuedAt s.menu s.hash w u := by
  intro m k es rel _ z out kept
  have top : evalWithAnswerFn w.h (root scanFull w.sk) = some r.pair := hpair ▸ fit.2.2.2.1
  obtain ⟨l, al, tl⟩ := htraced m z out kept
  exact ⟨OpeningWinner.opening_eq_issuedKey x off hsub top out (hexcl m) (hlive m z out kept),
    routedRows_pack hrows hdirect hprod fit out kept al tl⟩

#print axioms routedRows
#print axioms routedRows_pack
#print axioms issuedAt_of_routed
end CatalogMatch
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
