import Uniform2754TransportBottomDriverSegment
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
set_option maxRecDepth 1200
set_option exponentiation.threshold 10000
attribute [local irreducible] frame Channel.digestAt Channel.signedAt
namespace Channel
variable {sz : Sizes} {D : Type} (c : Channel sz D)
    (d : Dig) (r : Starts) (T : DigTab)
variable (x : D → Label)

set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false
theorem replay_cap (n L : ℕ) (t : Raw sz Bool) (es : History sz)
    (rel : D → Bool) (b : CoreState) (ok : TInv d r T b) :
    let f := c.ending d r T x t es rel n L b
    cap x (c.responding frame (fun z => digestAt f z.1 z.2) (signedAt f)) t es rel n L =
      cap x (c.responding frame T (opening d r T)) t es rel n L := by
  have h := c.replay_prefix d r T x n L t es rel b ok
  dsimp only at h
  rw [public_prefix,public_prefix] at h
  exact h
#print axioms replay_cap
end Channel
end
end Uniform2754.Compiler
