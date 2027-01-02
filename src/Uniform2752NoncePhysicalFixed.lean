import Uniform2752NonceFixedOutside

/-! NoncePhysicalFixed2752. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open ShrincsGolf
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace DirectColumn

open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open _root_.Alias29.U2754.Images (request Address RawTable install select scatter untouched)
open _root_.Alias29.Images.FieldTree (packHdr0)
set_option exponentiation.threshold 10000
set_option maxRecDepth 16000
variable {D : Finset Query} (sk : SecretKey)

open Uniform2754.Compiler
open _root_.Alias29.Contest (extend)

variable {V : Type} (d : Menu V) (S : SeedWords) (A : SaltWords)
    (h : Tables D) (sites : ∀ b, request (installationSeed sk) b ∈ D) (raw : RawTable)

theorem physical_fixed (q : D) :
    let O := d.ordinary S (extend D ∅ h)
    let G := O.installedGate D sk sites raw S A
    q.val ∉ freeP G.fams G.Δ G.sk →
      physical sk sites raw (joinWords (S,A)) h q = G.T q.val := by
  intro O G off
  by_cases hit : ∃ i, (matching sk D).rel q i
  · obtain ⟨i,e⟩ := hit
    have gen := matchedGen sk e
    rw [physical_hit sk sites raw _ h e]
    change genuineAt sk q i at e
    cases i with
    | inl l =>
      have dec : deepAt O.Δ q.val = some (seedCell sk l) := by
        rw [e.2]
        apply Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.decode
        change form l ≠ .out
        rw [e.1]
        contradiction
      exact (O.installed_seed D sk sites raw S A q.val gen dec rfl).symm
    | inr m =>
      change q.val = saltQuery sk m at e
      rw [e]
      exact (congrArg A (saltWire sk m).2.2.symm).trans (O.installed_salt D sk sites raw S A _ (saltWire sk m).2.1
        (saltWire sk m).1).symm
  rw [physical_miss sk sites raw _ h hit]
  have bg : (fun i : ↥D => O.Δ.bg i.val) = h := by
    funext i
    change extend D ∅ h i.val = h i
    simp only [extend,dif_pos i.property]
  have original : O.table D (installationSeed sk) sites raw q.val =
      install (installationSeed sk) D sites raw h q := by
    rw [Ordinary.table,dif_pos q.property,bg]
  refine original.symm.trans ?_
  by_cases gen : Gen sk q.val
  · refine Eq.trans ?_ (O.installed_read D sk sites raw S A q.val gen).symm
    have ns : ¬ Salt q.val := by
      intro s
      rcases gen with a|b
      · exact hit ⟨.inr (saltPayload q.val),saltAddress sk s a.2⟩
      · exact b.1 s
    rw [Ordinary.answers,if_neg ns]
    cases dec : deepAt O.Δ q.val with
    | none => rfl
    | some c =>
      have addr := deepAddress O.Δ dec
      have nz : c.2.2.val ≠ 0 := by
        intro z
        have seed : form c.1 = .seed := O.genuine_kind gen dec
        have eq : candS q.val = sk.toNat / 2^128 := (Or.resolve_left gen (fun a => ns a.1)).2.2
        rw [addr] at eq
        exact hit ⟨.inl c.1,seed,addr.trans (congrArg deepQuery (seedAddress sk c z eq))⟩
      simp only [if_neg nz]
      apply O.off
      rintro ⟨b,hb⟩
      have low := deep_low c
      rw [(deepAt_some O.Δ dec).2.2,← hb,request_low] at low
      contradiction
  · exact place_eq_off sk (O.placed D (installationSeed sk) sites raw sk
      (installationSeed_ok sk)) G.place gen off

#print axioms physical_fixed
end DirectColumn
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
