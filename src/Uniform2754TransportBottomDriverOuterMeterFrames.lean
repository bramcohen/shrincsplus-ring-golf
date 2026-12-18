import Uniform2754TransportBottomDriverOuterMeterWired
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
namespace Services.Network
open Channel
variable (x : Network) (q : ℕ) (h : DigTab) (o : Message → Ticket) (U : Table)

set_option maxRecDepth 1400
attribute [local irreducible] frame opening
variable (d : Tape q) (es : History x.sz) (k : Query)
theorem ordinary (e : frame k = none) :
    (response (x.start q) x.specs U d).read es k =
      (response (x.runtime q h o frame) (x.rows h o) U d).read es k := by
  simp only [start,specs,response,joined,panel,assemble]
  rw [fixed _ _ _ _ _ _ _ e,fixed _ _ _ _ _ _ _ e,entry_rt,entry_rt]
  split
  · rw [sb,sb]
    rfl
  rfl
theorem framed (j : Salt × Message) (e : frame k = some j) :
    (x.feed q U).digest es k (h j) =
      (response (x.runtime q h o frame) (x.rows h o) U d).read es k := by
  have ho : ¬inside (x.runtime q h o frame) (x.rows h o) U k := by
    rintro ⟨p,_,_,_,b,v,r,eq,_⟩
    exact no_frame e b v r eq
  exact ((fallback_read _ _ _ _ _ _ ho).trans (fixed2 x q h o es k frame j e)).symm
#print axioms ordinary
#print axioms framed
end Services.Network
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
