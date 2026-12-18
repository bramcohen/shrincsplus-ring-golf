import Uniform2754TransportBottomDriverTrace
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
set_option maxRecDepth 7000
set_option exponentiation.threshold 10000
attribute [local irreducible] frame
namespace Channel
variable {sz : Sizes} {D : Type} (c : Channel sz D)
    (d : Dig) (r : Starts) (T : DigTab)
variable (x : D → Label)
set_option backward.isDefEq.respectTransparency false
variable (es : History sz) (rel : D → Bool) (q : Query) (k : BitVec 256 → Branch sz D)
theorem frame_branch (z : Salt) (m : Message) :
    (c.hashBranch x (some (z,m)) q k es rel).player = Adv.hq z m (fun o =>
      let a := (cached q es).getD (c.fiber es q (PublicRun.visible x rel) o)
      (k a (.read q a :: es) rel).player) := rfl

theorem ordinary_branch :
    (c.hashBranch x none q k es rel).player =
      let a := (cached q es).getD (c.other es q (PublicRun.visible x rel))
      Adv.other (k a (.read q a :: es) rel).player := rfl

theorem sign_branch (m : Message) (next : Option (Signature sz) → Branch sz D) :
    (c.signBranch x m next es rel).player = Adv.sign m fun o =>
      let avail := fun i => rel i || c.grant es m i
      let a := c.payload es m (PublicRun.visible x avail) o
      (next a (.issue m a :: es) avail).player := rfl

#print axioms frame_branch
end Channel
end
end Uniform2754.Compiler
