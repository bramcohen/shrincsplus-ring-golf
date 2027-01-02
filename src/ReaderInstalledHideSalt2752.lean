import ReaderInstalledGrantSalt2752
import Uniform2752NonceGrantHide
import ReaderPhysicalSupplier2752

/-! Fixed-history salt agreement preserves installed hidden tests; validity
preserves the concrete unary source slot across label changes. -/

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open CappedWriter (size)
open Channel Channel.Live
open _root_.Alias29.U2752
open Short2755.Primary.RootGame.Alias29.Event (Grant)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

theorem grantHide_congr_at (k : P → Fin 3) (A : ℕ → ℕ)
    (g h : Hash) (es : History size)
    (same : ∀ m sig, Event.issue m (some sig) ∈ es →
      g (Issued.SplitSalt.ask m (Signer.IssueWire.wire.salt sig)) =
      h (Issued.SplitSalt.ask m (Signer.IssueWire.wire.salt sig))) :
    grantHide k A g es = grantHide k A h es := by
  funext x
  simp only [grantHide, tickets_congr point2752 g h es same]

#print axioms grantHide_congr_at
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.Supplier
open Physical (Slot)
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem Cache.selected_eq_of_valid (c d : Cache) (s : Slot)
    (variable : VariableSlot s) (hc : c.valid s) (hd : d.valid s) :
    c.selected s = d.selected s := by
  simp [Cache.selected, variable, hc, hd]

#print axioms Cache.selected_eq_of_valid
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.Supplier
