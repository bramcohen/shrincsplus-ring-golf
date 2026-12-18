import Uniform2754TransportBottomDriverOuterMeterPhysical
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
namespace Outer
namespace Joint
namespace Services
open Channel
variable {sz : Sizes} {K : Type} {n : ℕ} (c : Common sz) (ss : Place → Spec sz) (U : Table) (d : Tape n)

structure Feed (sz : Sizes) where
  issue : History sz → Message → Option (Salt × _root_.Alias29.Digest.Answer) → Option (Signature sz)
  digest : History sz → Query → Option _root_.Alias29.Digest.Answer → BitVec 256
variable (f : Feed sz)
def channel : Channel sz (Empty × Coord) where
  grant _ _ _ := false
  payload es m _ := f.issue es m
  fiber es q _ := f.digest es q
  other es q _ := (response c ss U d).read es q
theorem immediate (es : History sz) (q : Query) (i : Fin n)
    (at_i : es.length = i.val) (e : Tape n) (same : d i = e i) :
    (response c ss U d).read es q = (response c ss U e).read es q := by
  have ok : es.length < n := at_i.trans_lt i.isLt
  have he : (⟨es.length,ok⟩ : Fin n) = i := Fin.ext at_i
  simp only [response,joined,panel,assemble,entry]
  split
  · simp only [sb,readout,portion,dif_pos ok,he,same]
  rfl
theorem in_time : Timed (fun t : Tape n => channel c ss U t f) 0 := by
  constructor
  intro i es at_i v w same
  exact ⟨rfl,rfl,rfl,funext fun q => funext fun _ => immediate c ss U v es q i (by simpa using at_i) w same⟩
def zeroLabel : Empty × Coord → Label := fun _ => (0,0)
#print axioms in_time
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
