import Uniform2754StatusKey
import Uniform2754TransportBottomSelectors
/-!
# Status §2.3: the header facts

Status note `docs/reduction/Uniform2754WorkerThreeStatus.md`, §§2.1 and 2.3.

L is `IsLocal` (a one-block query at a `LocalKey` cell, Status Overlay/Key modules); A and M are
fixed here by their word-zero test, `SeedOrMsg` (word zero 2 or 3, read as `addr q % 2^64`).
`header_outside` and `root_headers` show the group, chain, tip, join and root headers lie
outside all three, so they give `htable`/`hroot` of `keygen_const` with `V = SeedOrMsg`
once the plan's queries are shown to carry these headers.
-/
set_option autoImplicit false
namespace Uniform2754.Compiler.Tape
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Projection Stopped Stopped.Reader
open _root_.Alias29.TableRun
open Windows RateAudit Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp.EvalDist
open scoped ENNReal
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures strong usable)

namespace Outer
namespace Joint
namespace Services
namespace StatusClasses

/-! ## The sets of §2.1 by word zero -/

/-- The three root headers have low twelve bits 512, 2560, 2560. -/
theorem root_headers (q : Query)
    (h : addr q % 2^64 = 0x80003200 ∨ addr q % 2^64 = 0x80003a00 ∨ addr q % 2^64 = 0x280003a00) :
    ¬ (IsLocal q ∨ SeedOrMsg q) :=
  header_outside q (by omega)

#print axioms local_tags
#print axioms header_outside
#print axioms root_headers

end StatusClasses
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
