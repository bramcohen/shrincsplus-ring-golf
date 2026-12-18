import Uniform2754TransportBottomDriverEagerPrefix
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
variable (decode : Query → Option (Salt × Message)) (h : DigTab) (s : Message → Option (Salt × Answer))
def selected (es : History sz) (q : Query) (v : View D) (a : Option (Salt × Message)) :=
  match a with
  | none => c.other es q v
  | some z => c.fiber es q v (h z)
def responding : Service sz D where
  grant := c.grant
  sign es m v := c.payload es m v (s m)
  answer es q v := c.selected h es q v (decode q)
theorem step_public (prev : Post sz D) :
    c.step x decode h s prev = capStep x (c.responding decode h s) prev := by
  funext t es rel L
  cases t with
  | done => rfl
  | sign m k => cases L <;> rfl
  | ask q k =>
    let v := PublicRun.visible x rel
    let aux := fun (r : BitVec 256) =>
      ((Raw.ask q k,es),rel) :: prev (k r) (.read q r :: es) rel L
    change c.prefixAsk x h (decode q) q k prev L es rel =
      aux ((cached q es).getD (c.selected h es q v (decode q)))
    cases decode q <;> rfl

theorem public_prefix (n : ℕ) :
    c.prefixOf x decode h s n =
      fun t es rel L => cap x (c.responding decode h s) t es rel n L := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefix_succ,step_public,ih]
    rfl
#print axioms public_prefix
end Channel
end
end Uniform2754.Compiler
