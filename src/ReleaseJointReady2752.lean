import ReaderVerifierRelease2752

open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open _root_.Alias29.U2752 (size)
open _root_.Alias29.U2752.Verifier.Reference (Decoded)
open _root_.Alias29.U2754.Digest (Answer)
open _root_.Alias29.U2754.DigestP (Point)
open Short2755.Primary.RootGame.Alias29.External
open Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P (event)
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Channel Channel.Live
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease

set_option autoImplicit false

theorem Ready2752.ReleaseJoint.checked
  {K : Type} (pg : Programs size) (sk : SecretKey)
    (h : Hash) (p : Service size (K × Coord)) (t : Raw size Bool)
    (x : K × Coord → Label) (N : Nat) (Kp Gen Fail E : Prop)
    (bad : Nat → Prop) (P : Point)
    (supply : Kp → ¬ Gen → (¬ ∃ j < N, bad j) →
      (∀ i ≤ N, real pg sk h p t i = Run p t x i) → ¬ Fail → ¬ E →
      let es := (Run p t x N).1.2
      ∃ (xs : List Answer) (y : Answer) m pk (d : Decoded h m) need log g r T,
        Machine pg sk h m pk d es need log ∧
        Nonempty (Installed pg sk h m d es need P xs y E g r T)) :
    ∃ b : List Answer × Answer,
      StepsOff pg sk h p t x (fun _ => 1) Kp bad Gen False Fail False E
        P b.1 b.2 N ∧
      (Kp → ¬ Gen → (¬ ∃ j < N, bad j) →
        (∀ i ≤ N, real pg sk h p t i = Run p t x i) →
        event P b.1 b.2 → E) := by
  by_cases hC :
      Kp ∧ ¬ Gen ∧ (¬ ∃ j < N, bad j) ∧
        (∀ i ≤ N, real pg sk h p t i = Run p t x i) ∧ ¬ Fail ∧ ¬ E
  · rcases hC with ⟨kp, ng, nb, ag, nf, ne⟩
    rcases supply kp ng nb ag nf ne with ⟨xs, y, m, pk, d, need, log, g, r, T, hm, hi⟩
    refine ⟨(xs, y), release_pair pg sk h p t x N Kp Gen Fail E bad P xs y ?_ ?_⟩
    · intro hf
      exact (nf hf).elim
    · intro _ _ _ _ _ _
      exact ⟨m, pk, d, need, log, g, r, T, hm, hi⟩
  · refine ⟨([], 0), release_pair pg sk h p t x N Kp Gen Fail E bad P [] 0 (fun _ => rfl) ?_⟩
    intro kp ng nb ag nf ne
    exact (hC ⟨kp, ng, nb, ag, nf, ne⟩).elim

#print axioms Ready2752.ReleaseJoint.checked
