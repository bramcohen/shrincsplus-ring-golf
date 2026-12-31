import Uniform2752NonceReachedReads

/-! IssuedRoots2752. Preserve both payment witnesses when specializing comparison. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (Trial size)
open Channel Channel.Live
open Uniform2752.Reader.PM
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
namespace ReturnChoice.Source

variable {V : Type} {s : Source V} {D : Finset Query} {rule : ReceiptRule}

theorem reachedByRow :
    s.ReachedComparisonsBy D rule ↔
    ∀ (w v : Trial Empty) m n z y, s.Reached D w m z → s.Reached D v n y →
      ∀ q, q = issuedKey w m z → q = issuedKey v n y →
      ∀ l r : Receipt, l.At s w m q z → r.At s v n q y →
        Traced l → Traced r → rule w m z l → rule v n y r → l.Shared r →
        s.catalogGuard q → l.Calls → r.Calls →
        l.x.rowIndex = r.x.rowIndex → l.Comparisons r := by
  constructor
  · intro compare w v m n z y a b q i j l r left right tl tr pl pr shared _ _ _ _
    exact compare w v m n z y a b q i j l r left right tl tr pl pr shared
  · intro compare w v m n z y a b q i j l r left right tl tr pl pr shared
    exact compare w v m n z y a b q i j l r left right tl tr pl pr shared
      (a.guard left) (Receipt.callsOf tl) (Receipt.callsOf tr) shared.row

#print axioms reachedByRow
end ReturnChoice.Source
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
