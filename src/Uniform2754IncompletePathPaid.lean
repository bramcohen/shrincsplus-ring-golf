import Uniform2754IncompletePathRates
import Uniform2754IncompletePathWindow
import Uniform2754IncompletePathBox
import Uniform2754IncompletePathDirect
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
namespace PathBill
open _root_.Uniform2754.IncompletePath
open _root_.Uniform2754.IncompleteRows (Row rate)
variable {k : Fin 3} {v : Box n}

structure Checks (n : ℕ) : Prop where
  guard : tRet = (34070,65025)
  sends : SendChecks
  windows : WindowChecks n

theorem Checks.paid (data : Checks n) (lo : 4 ≤ n) (hi : n ≤ 28)
    (start : 1 ≤ t) (stop : t ≤ 44) : PaidAt k n t (path n t) :=
  chain (direct data.guard) (advance (data.windows.localCap lo hi) (data.sends.rates n)) start stop

theorem Checks.box (data : Checks n) (lo : 4 ≤ n) (hi : n ≤ 28)
    (start : 1 ≤ t) (stop : t ≤ 44) (A : Row t) (m : Ready v k t) :
    (v.weight : ℚ) * probability (v.hits k t) ≤
      v.mass k t * (rate A.windows A.roots A.rho n t 0 .path : ℚ) :=
  boxBound A m (data.paid lo hi start stop)

#print axioms Checks.paid
#print axioms Checks.box
end PathBill
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
