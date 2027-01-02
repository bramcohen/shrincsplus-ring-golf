import ReaderInstalledLiveFees2752
import ReaderInstalledMessage2752

/-! See ReaderChargedAsk2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf
open CappedWriter (size)
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Projection (frame frame_eq)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Alias29.U2754.Images (request)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling (installationSeed)
open ReaderService (padding padding_unframed)
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000

private theorem frame_of_low_ne_three {q : Query} (h : q.2.toNat % 256 ≠ 3) :
    frame q = none := by
  cases eq : frame q with
  | none => rfl
  | some l =>
    have header := msg_low l.2 l.1
    rw [← frame_eq.mp eq] at header
    exact (h header).elim

private theorem frame_ring_query {q : Query} {r : Uniform2754.Calls.Wire.Ring}
    (eq : q = ringQuery r) : frame q = none := by
  have header : q.2.toNat % 256 = 231 := by
    rw [eq]
    simp only [ringQuery, BitVec.toNat_ofNat, Nat.mod_eq_of_lt r.bound, ring_low]
  exact frame_of_low_ne_three (by omega)

def ChargeAsk {sz : Sizes} {K : Type} (p : Service sz (K × Coord)) (t : Raw sz Bool)
    (labels : K × Coord → Label) (i : ℕ) : Prop :=
  ∃ q es, Ask p t labels i q es ∧ frame q = none ∧ (q = padding ∨ cached q es = none)

private theorem chargeAsk_of_deep {sz : Sizes} {K : Type} {n i : ℕ}
    {Δ : Deep sz K} {labels : K × Coord → Label} {t : Raw sz Bool} {d : Tp n}
    (deep : DeepEvent Δ labels t d i) : ChargeAsk ((schema Δ).service d) t labels i := by
  obtain ⟨q,k,es,rel,cell,_,path,miss,hit,_⟩ := deep
  have header := deep_low cell
  rw [(deepAt_some Δ hit).2.2] at header
  exact ⟨q,es,⟨k,rel,path⟩,frame_of_low_ne_three (by omega),.inr miss⟩

theorem chargeAsk_of_r6 {Ω V : Type} [Fintype Ω] {Q : ℕ} {D : Finset Query}
    (B : Draw Ω Empty V (Q - 6) D) (GD : GridData size Empty V {ω // B.usable ω})
    (ω : {ω // B.usable ω}) (i : Fin (Q - 6))
    (upper : ∀ q ∈ (GD.U ω).cells, frame q = none)
    (active : (LiveFees.r6Kind B GD ω i.val).isSome) :
    ChargeAsk (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i.val := by
  unfold LiveFees.r6Kind at active
  simp only [dif_pos i.isLt] at active
  split at active
  · rename_i first
    change First (some (Run (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i.val)) at first
    generalize path : Run (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i.val = z at first
    obtain ⟨⟨node,es⟩,rel⟩ := z
    cases node with
    | done => cases first
    | sign => cases first
    | ask q k =>
      exact ⟨q,es,⟨k,rel,path⟩,unframed (first_form first),.inr first.2⟩
  · split at active
    · rename_i star
      obtain ⟨es,path⟩ := star
      exact ⟨padding,es,path,padding_unframed,.inl rfl⟩
    · split at active
      · rename_i mid
        obtain ⟨q,k,es,rel,r,path,miss,hit,_⟩ := mid
        exact ⟨q,es,⟨k,rel,path⟩,frame_ring_query ((GD.M ω).dec_enc q r hit),.inr miss⟩
      · split at active
        · rename_i deep
          exact chargeAsk_of_deep deep
        · split at active
          · rename_i dq
            rcases dq with deep | ⟨q,k,es,rel,r,path,miss,hit,_⟩
            · exact chargeAsk_of_deep deep
            · exact ⟨q,es,⟨k,rel,path⟩,frame_ring_query ((GD.Q ω).dec_enc q r hit),.inr miss⟩
          · split at active
            · rename_i up
              obtain ⟨q,k,es,rel,path,miss,member,_⟩ := up
              exact ⟨q,es,⟨k,rel,path⟩,upper q member,.inr miss⟩
            · cases active

section Installed

variable {V J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (rows : Member F T a D R → SignedRow V) (Q : ℕ)
    [MemberTab (Member F T a D R) D]
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q - 6) → Half → Half → Tables D)

theorem installed_upper_unframed
    (ω : {ω : SignedRow.carrier rows Q sites // (SignedRow.installedDraw rows Q sites back).usable ω})
    (q : Query) (member : q ∈ ((WalkGates.installedGridData rows Q sites back).U ω).cells) :
    frame q = none := by
  let t := SignedRow.member (SignedRow.compiled rows Q) sites (Q - 6) back ω
  let m := (SignedRow.prepare (SignedRow.compiled rows Q) t).menu
  change q ∈ (m.upper (ordinaryHash t)).cells at member
  have header := Physical.upper_low (Physical.actualUpper m.keep) (m.rawUpper (ordinaryHash t)) q member
  exact frame_of_low_ne_three (by omega)

theorem installed_chargeAsk
    (ω : {ω : SignedRow.carrier rows Q sites // (SignedRow.installedDraw rows Q sites back).usable ω})
    (i : Fin (Q - 6)) :
    let B := SignedRow.installedDraw rows Q sites back
    let GD := WalkGates.installedGridData rows Q sites back
    (LiveFees.r6Kind B GD ω i.val).isSome →
      ChargeAsk (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i.val :=
  chargeAsk_of_r6 _ _ ω i (installed_upper_unframed rows Q sites back ω)

end Installed

#print axioms chargeAsk_of_r6
#print axioms installed_upper_unframed
#print axioms installed_chargeAsk
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
