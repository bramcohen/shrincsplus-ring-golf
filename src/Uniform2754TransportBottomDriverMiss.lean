import Uniform2754TransportBottomDriverAlign
namespace Uniform2754.Compiler
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport (Table original)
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
variable (m : Width) (pos : Place) (key : Menu.Answer)
 (policy : Bottom.EnvironmentData → Calls.Request) (fuel : ℕ)
 (again : List (Owner m)) (fs : List (Visit (physicalLayout m pos)))
 {sz : Sizes} (pg : Programs sz) (sk : SecretKey) (oracle : Table → Hash)
 (tp : Coins) (adv : Adversary sz) (Q : ℕ)
abbrev SetupAt (sz : Sizes) := Data → Cursor (Owner m) (Book m) →
 (Owner m × Coord → Finset Label) → Service sz (Owner m × Coord) × PublicKey
variable (setup : SetupAt m sz)
end
end Uniform2754.Compiler
