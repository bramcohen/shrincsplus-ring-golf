import Uniform2754TransportBottomDriverLater
namespace Uniform2754.Compiler
open ShrincsGolf OracleComp OracleSpec
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection
 (Trace Dig DigTab Starts frame opening askHash askSign askHash_ok askSign_ok)
open _root_.Alias29.TableRun
open _root_.Alias29.Digest (Answer)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Short2755.Primary.RootGame.Counter92 (Salt)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 3500
set_option exponentiation.threshold 10000
attribute [local irreducible] frame
namespace Channel
variable {sz : Sizes} {D : Type} (c : Channel sz D)
 (d : Dig) (r : Starts) (T : DigTab)
variable (x : D → Label)
abbrev Post (sz : Sizes) (D : Type) :=
 Raw sz Bool → History sz → (D → Bool) → ℕ → List (RunState sz D)
def ending (t : Raw sz Bool) (es : History sz) (rel : D → Bool)
    (n L : ℕ) (b : CoreState) :=
 (erun d r T (c.project x t es rel).player n L b).1
end Channel
end
end Uniform2754.Compiler
