import ReaderInstalledGrant2752

/-! Agreement on the salt queries already issued in a history preserves the
installed ticket set and the corresponding release test. -/

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open CappedWriter
open Channel Channel.Live
open _root_.Alias29.U2752
open _root_.Alias29.U2754.DigestP (Point)
open Short2755.Primary.RootGame.Alias29 (Site)
open Short2755.Primary.RootGame.Alias29.Event (Grant)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

theorem tickets_congr (pt : Point) (h g : Hash)
    (es : History CappedWriter.size)
    (same : ∀ m sig, Event.issue m (some sig) ∈ es →
      h (Issued.SplitSalt.ask m (Signer.IssueWire.wire.salt sig)) =
      g (Issued.SplitSalt.ask m (Signer.IssueWire.wire.salt sig)))
    (p : P) : tickets pt h es p = tickets pt g es p := by
  ext b
  constructor
  · rintro ⟨m, sig, event, eq⟩
    refine ⟨m, sig, event, ?_⟩
    rw [← same m sig event]
    exact eq
  · rintro ⟨m, sig, event, eq⟩
    refine ⟨m, sig, event, ?_⟩
    rw [same m sig event]
    exact eq

theorem available_congr (pt : Point) (h g : Hash)
    (k : P → Fin 3) (A : ℕ → ℕ) (es : History CappedWriter.size)
    (same : ∀ m sig, Event.issue m (some sig) ∈ es →
      h (Issued.SplitSalt.ask m (Signer.IssueWire.wire.salt sig)) =
      g (Issued.SplitSalt.ask m (Signer.IssueWire.wire.salt sig)))
    (l : Loc) : available pt h k A es l = available pt g k A es l := by
  simp only [available, tickets_congr pt h g es same]

#print axioms tickets_congr
#print axioms available_congr
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
