import ReaderInstalledLiveFees2752

/-! Charged R6 positions are unframed asks with a fresh key or the reserved padding key. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LiveFees

open ShrincsGolf Finset
open _root_.Alias29.U2752 (images2752)
open _root_.Alias29.U2754.Images (request installationSeed)
open _root_.Uniform2752.Reader.Prep (Tags)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open CappedWriter (size)
open Uniform2754.Menu.Transport.QueueSite (Coord)
open Uniform2754.Compiler.Tape.Channel
open Uniform2754.Compiler.Tape.Channel.Live
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeter (actionTable2752)
open Short2755.Primary.RootGame.Alias29.External.Projection (frame)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000

private theorem frame_none_of_byte {q : Query} (h : q.2.toNat % 256 ≠ 3) :
    frame q = none := by
  apply Alias29.Shortage.Replay.plain
  rw [qLow_eq, Nat.mod_mod_of_dvd _ (by norm_num : 256 ∣ 65536)]
  exact h

private theorem frame_none_ring (r : Uniform2754.Calls.Wire.Ring) :
    frame (ringQuery r) = none := by
  apply frame_none_of_byte
  simp only [ringQuery, BitVec.toNat_ofNat, Nat.mod_eq_of_lt r.bound, ring_low]
  decide

variable {Ω V : Type} [Fintype Ω] {Q : ℕ} {D : Finset Query}
  (B : Draw Ω Empty V (Q - 6) D)
  (GD : GridData images2752.sizes Empty V {ω : Ω // B.usable ω})

theorem r6Kind_eligible_ask (ω : {ω : Ω // B.usable ω}) {i : ℕ}
    (hi : i < Q - 6) (upperPlain : ∀ q ∈ (GD.U ω).cells, frame q = none)
    (active : r6Kind B GD ω i ≠ none) :
    ∃ q es, Ask (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i q es ∧
      frame q = none ∧ (q = starQuery ∨ cached q es = none) := by
  let service := gridServiceP GD.Δ B.suffix ω
  have ofDeep (hit : DeepEvent (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω) i) :
      ∃ q es, Ask service (B.tree ω) (B.labels ω) i q es ∧ frame q = none ∧
        (q = starQuery ∨ cached q es = none) := by
    obtain ⟨q, k, es, rel, cell, _, run, miss, atCell, _⟩ := hit
    have byte : q.2.toNat % 256 = 231 := by
      rw [← (deepAt_some (GD.Δ ω) atCell).2.2, deep_low cell]
    exact ⟨q, es, ⟨k, rel, run⟩, frame_none_of_byte (by omega), .inr miss⟩
  unfold r6Kind at active
  rw [dif_pos hi] at active
  dsimp only at active
  by_cases first : First (states (B.labels ω) service (B.tree ω) (Q - 6) ⟨i, hi⟩)
  · change First (some (Run service (B.tree ω) (B.labels ω) i)) at first
    generalize run : Run service (B.tree ω) (B.labels ω) i = z at first
    obtain ⟨⟨action, es⟩, rel⟩ := z
    cases action with
    | done _ => exact False.elim first
    | sign _ _ => exact False.elim first
    | ask q k =>
        change Form q ∧ cached q es = none at first
        exact ⟨q, es, ⟨k, rel, run⟩, unframed first.1, .inr first.2⟩
  rw [if_neg first] at active
  by_cases star : Star service (B.tree ω) (B.labels ω) i
  · obtain ⟨es, ask⟩ := star
    have byte : starQuery.2.toNat % 256 = 255 := padQ_low
    exact ⟨starQuery, es, ask, frame_none_of_byte (by omega), .inl rfl⟩
  rw [if_neg star] at active
  by_cases mid : HitMid (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω)
      (GD.M ω) (GD.hid ω) i
  · obtain ⟨q, k, es, rel, r, run, miss, decoded, _⟩ := mid
    have plain : frame q = none := by
      rw [(GD.M ω).dec_enc q r decoded]
      exact frame_none_ring r
    exact ⟨q, es, ⟨k, rel, run⟩, plain, .inr miss⟩
  rw [if_neg mid] at active
  by_cases deep : DeepEvent (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω) i
  · exact ofDeep deep
  rw [if_neg deep] at active
  by_cases low : HitDQ (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω)
      (GD.Q ω) (GD.zavail ω) i
  · rcases low with hit | ⟨q, k, es, rel, r, run, miss, decoded, _⟩
    · exact ofDeep hit
    · have plain : frame q = none := by
        rw [(GD.Q ω).dec_enc q r decoded]
        exact frame_none_ring r
      exact ⟨q, es, ⟨k, rel, run⟩, plain, .inr miss⟩
  rw [if_neg low] at active
  by_cases upper : HitUp (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω) (GD.U ω) i
  · obtain ⟨q, k, es, rel, run, miss, cell, _⟩ := upper
    exact ⟨q, es, ⟨k, rel, run⟩, upperPlain q cell, .inr miss⟩
  rw [if_neg upper] at active
  exact (active rfl).elim

theorem r6Row_charged_ask (ω : {ω : Ω // B.usable ω}) {i : ℕ}
    (upperPlain : ∀ q ∈ (GD.U ω).cells, frame q = none)
    (fee : 0 < (actionTable2752 (r6Row B GD ω i)).fee) :
    ∃ q es, Ask (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i q es ∧
      frame q = none ∧ (q = starQuery ∨ cached q es = none) := by
  have active : r6Kind B GD ω i ≠ none := by
    intro inactive
    have row : r6Row B GD ω i = 0 := by simp [r6Row, inactive]
    rw [row] at fee
    change (0 : ℚ) < 0 at fee
    exact lt_irrefl _ fee
  have hi : i < Q - 6 := by
    by_contra past
    apply active
    simp [r6Kind, past]
  exact r6Kind_eligible_ask B GD ω hi upperPlain active

theorem installed_upperPlain {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    [MemberTab (Member F T a D R) D]
    (rows : Member F T a D R → SignedRow V) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q - 6) → Half → Half → Tables D)
    (ω : {ω : SignedRow.carrier rows Q sites // (SignedRow.installedDraw rows Q sites back).usable ω}) :
    ∀ q ∈ ((WalkGates.installedGridData rows Q sites back).U ω).cells, frame q = none := by
  intro q mem
  let t := SignedRow.indexAt rows Q sites back ω
  let r := SignedRow.prepare (SignedRow.compiled rows Q) t
  let h := _root_.Alias29.Contest.extend D ∅ (MemberTab.tab t)
  change q ∈ (Physical.upperData (Physical.actualUpper r.menu.keep) (r.menu.rawUpper h)).cells at mem
  have byte := Physical.upper_low (Physical.actualUpper r.menu.keep) (r.menu.rawUpper h) q mem
  apply frame_none_of_byte
  rcases byte with zero | four <;> omega

#print axioms r6Kind_eligible_ask
#print axioms r6Row_charged_ask
#print axioms installed_upperPlain
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LiveFees
