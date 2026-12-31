import Uniform2754TransportBottomDriverAlign
import Alias29ColumnSync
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
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000
attribute [local irreducible] frame
structure Channel (sz : Sizes) (D : Type) where
 grant : History sz → Message → D → Bool
 payload : History sz → Message → View D → Option (Salt × Answer) → Option (Signature sz)
 fiber : History sz → Query → View D → Option Answer → BitVec 256
 other : History sz → Query → View D → BitVec 256
namespace Channel
variable {sz : Sizes} {D : Type} (c : Channel sz D)
 (d : Dig) (r : Starts) (T : DigTab)
variable (x : D → Label)
abbrev Branch (sz : Sizes) (D : Type) := History sz → (D → Bool) → Trace (Bool × History sz)
def hashBranch (kind : Option (Salt × Message)) (q : Query) (next : BitVec 256 → Branch sz D) (es : History sz) (rel : D → Bool) :=
 let v := PublicRun.visible x rel
 match kind with
 | some (s,m) => Trace.digest s m fun o =>
   let a := (cached q es).getD (c.fiber es q v o)
   next a (.read q a :: es) rel
 | none =>
   let a := (cached q es).getD (c.other es q v)
   Trace.other (next a (.read q a :: es) rel)
def signBranch (m : Message) (next : Option (Signature sz) → Branch sz D) (es : History sz)
    (rel : D → Bool) :=
 Trace.sign m fun o =>
  let avail := fun i => rel i || c.grant es m i
  let a := c.payload es m (PublicRun.visible x avail) o
  next a (.issue m a :: es) avail
def project : Raw sz Bool → Branch sz D :=
 Raw.rec (motive:=fun _ => Branch sz D) (fun a es _ => Trace.done (a,es))
  (fun q _ next => c.hashBranch x (frame q) q next) (fun m _ next => c.signBranch x m next)
abbrev CoreState := Core Salt Message Answer
abbrev RunState (sz : Sizes) (D : Type) := Session sz × (D → Bool)
end Channel
end
end Uniform2754.Compiler
