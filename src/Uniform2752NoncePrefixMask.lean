import Uniform2752NonceOfferIssuedEvidence

/-! NoncePrefixMask2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open CappedWriter (Trial size programs PanelData)
open Channel Channel.Live Uniform2752.Reader.PM
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.Alias29.External.Projection (opening)
open Short2755.Primary.RootGame.Alias29.External (config)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.LogCap (tailEntry saltAt)
open _root_.Alias29.U2752.SignerLog.Reader (Winner)
open Uniform2752.Digest.Payment (held)
open BankHistory (picked Earlier maskScan)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000

namespace ReturnChoice.Source
variable {V : Type} (s : Source V) (D : Finset Query)

def Wins (p : P) : Prop :=
  ∃ w m y, s.Reached D w m y ∧ w.place m y = p

def Before (p : P) : Prop :=
  ∃ w m y, s.Reached D w m y ∧
    ∃ i < 2^25, Signer.IssueWire.wire.salt y = saltAt (tailEntry w.sk m) w.h i ∧
      picked w m s.pair i = some (w.place m y) ∧ Earlier w m s.pair i ∧
      ∃ k < i, picked w m s.pair k = some p

def PrefixMask (A : P → Prop) : Prop :=
  (∀ p, s.Wins D p → A p) ∧ (∀ p, s.Before D p → ¬ A p)

theorem prefixMask_iff :
    (∃ A, s.PrefixMask D A) ↔ ∀ p, s.Wins D p → ¬ s.Before D p := by
  constructor
  · rintro ⟨A,on,off⟩ p win early
    exact off p early (on p win)
  · exact fun h => ⟨s.Wins D,fun _ w => w,fun p b w => h p w b⟩

theorem prefixMask_agrees_iff (Seen B : P → Prop) :
    (∃ A, s.PrefixMask D A ∧ ∀ p, Seen p → (A p ↔ B p)) ↔
      (∀ p, s.Wins D p → ¬ s.Before D p) ∧
      (∀ p, Seen p → s.Wins D p → B p) ∧
      (∀ p, Seen p → s.Before D p → ¬ B p) := by
  constructor
  · rintro ⟨A,mask,agrees⟩
    exact ⟨fun p win before => mask.2 p before (mask.1 p win),
      fun p seen win => (agrees p seen).mp (mask.1 p win),
      fun p seen before yes => mask.2 p before ((agrees p seen).mpr yes)⟩
  · rintro ⟨disjoint,winning,earlier⟩
    let A (p : P) := s.Wins D p ∨ (Seen p ∧ B p)
    refine ⟨A,⟨fun _ win => Or.inl win, ?_⟩, ?_⟩
    · intro p before yes
      rcases yes with win | ⟨seen,verdict⟩
      · exact disjoint p win before
      · exact earlier p seen before verdict
    · intro p seen
      constructor
      · rintro (win | ⟨_,verdict⟩)
        · exact winning p seen win
        · exact verdict
      · exact fun verdict => Or.inr ⟨seen,verdict⟩

theorem wins_active (p : P) (win : s.Wins D p) : s.menu.active p := by
  obtain ⟨w,m,y,reach,rfl⟩ := win
  rw [← reach.fit.2.1]
  exact reach.kept

#print axioms prefixMask_iff
#print axioms prefixMask_agrees_iff
#print axioms wins_active

variable {s D} {Ω : Type} {N : ℕ} {B : Draw Ω Empty V N D}
    {ω : {o // B.usable o}} {a b : Half} {w : Trial Empty} {r : Signing}
    {m : Message} {y : Signature size}

theorem Reached.prefixOpening (reach : s.Reached D w m y)
    (x : r.Match s.menu s.hash w B ω a b s.seed) (off : r.selector = none)
    (pair : r.pair = s.pair) (mask : s.PrefixMask D r.accepted) :
    opening (config r.game) (starts r.salt) (r.digest s.menu s.hash) m =
      some (issuedKey w m y) := by
  obtain ⟨i,hi,salt,pick,prior,_⟩ := winnerOf reach.fit reach.out
  let panel := x.panel off
  let c := (maskScan w m r.pair r.accepted).scan
  have win : Winner c panel.d panel.r panel.H m i := by
    refine ⟨hi.trans_le panel.room,fun k hk => x.cells off m k (hk.trans_lt hi),?_,?_⟩
    · intro k lt p hit
      change picked w m r.pair k = some p at hit
      have early : s.Before D p := ⟨w,m,y,reach,i,hi,salt,pick,prior,k,lt,by rwa [pair] at hit⟩
      have dead : held r.accepted p = false := by
        unfold held
        exact decide_eq_false (mask.2 p early)
      refine .inl ⟨3,?_⟩
      change (maskScan w m r.pair r.accepted).failed k .owner
      intro q eq v addr
      have same : q = p := Option.some.inj (eq.symm.trans hit)
      have atQ : v = q := addr
      exact (atQ.trans same).symm ▸ dead
    · refine ⟨w.place m y,?_,?_⟩
      · change picked w m r.pair i = _
        rwa [pair]
      · change held r.accepted (w.place m y) = true
        unfold held
        exact decide_eq_true (mask.1 _ ⟨w,m,y,reach,rfl⟩)
  have keyEq : issuedKey w m y = (panel.d.line (panel.r m) i,c.answer i) := by
    apply Prod.ext
    · exact salt.trans (Trial.panelSalt panel m i hi)
    · change (w.h (Issued.SplitSalt.ask m (Signer.IssueWire.wire.salt y))).toFin = _
      have line : Signer.IssueWire.wire.salt y = panel.d.line (panel.r m) i :=
        salt.trans (Trial.panelSalt panel m i hi)
      rw [line,panel.frame m i hi] <;> rfl
  exact win.lookup.trans (congrArg some keyEq.symm)

#print axioms Reached.prefixOpening
end ReturnChoice.Source
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
