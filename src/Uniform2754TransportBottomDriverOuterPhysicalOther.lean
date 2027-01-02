import Uniform2754TransportBottomDriverOuterPhysicalRetry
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
attribute [local irreducible] frame opening
set_option maxRecDepth 900
section
section
variable (z : Network) (q : ℕ) (U : Table) (d : Tape q)
    (g : History z.sz → Query → Option _root_.Alias29.Digest.Answer → BitVec 256)
def substitute : Network := {z with fallback := ⟨z.fallback.issue,g⟩}
def issued (decode : Query → Option (Salt × Message)) (es : History z.sz) (m : Message) (y : Ticket) :=
  (response (z.runtime q baseH (fun _ => y) decode) (z.rows baseH (fun _ => y)) U (fun _ : Fin q => 0)).sign es m
theorem same_abstract (decode : Query → Option (Salt × Message)) (es : History z.sz) (m : Message) (y : Ticket) :
    (z.substitute g).issued q U decode es m y = z.issued q U decode es m y := by
  exact fallback_sign (z.runtime q baseH (fun _ => y) decode) (z.rows baseH (fun _ => y)) U (fun _ : Fin q => 0)
    ((z.substitute g).runtime q baseH (fun _ => y) decode).fallback es m rfl
end

variable (z : Network) (q : ℕ) (U : Table) (d : Tape q)
    (g : History z.sz → Query → Option _root_.Alias29.Digest.Answer → BitVec 256)

def issueWith (rd : History z.sz → Query → BitVec 256) (es : History z.sz) (m : Message) (y : Ticket) :=
  (response {z.c with adv := underCap z.c.adv q, fallback := ⟨rd,fun e t => z.fallback.issue e t y⟩}
    (z.rows baseH (fun _ => y)) U (fun _ : Fin q => 0)).sign es m
theorem issue_independent (rd rd' : History z.sz → Query → BitVec 256) (es : History z.sz) (m : Message) (y : Ticket) :
    (z.substitute g).issueWith q U rd es m y = z.issueWith q U rd' es m y := by
  exact fallback_sign {z.c with adv := underCap z.c.adv q, fallback := ⟨rd',fun e t => z.fallback.issue e t y⟩}
    (z.rows baseH (fun _ => y)) U (fun _ : Fin q => 0) ⟨rd,fun e t => z.fallback.issue e t y⟩ es m rfl
theorem same_issue : ((z.substitute g).feed q U).issue = (z.feed q U).issue := by
  funext es m y
  exact issue_independent z q U g ((z.substitute g).master q baseH (fun _ => y)).fallback.read
    (z.master q baseH (fun _ => y)).fallback.read es m y
end

variable (z : Network) (q : ℕ) (U : Table) (d : Tape q)
    (g : History z.sz → Query → Option _root_.Alias29.Digest.Answer → BitVec 256)

theorem same_other (decode : Query → Option (Salt × Message)) (es : History z.sz) (k : Query) (h : decode k = none) :
    (response ((z.substitute g).runtime q baseH (fun _ => none) decode) z.specs U d).read es k =
      (response (z.runtime q baseH (fun _ => none) decode) z.specs U d).read es k := by
  refine fallback_read_eq (z.runtime q baseH (fun _ => none) decode) z.specs U d
    ((z.substitute g).runtime q baseH (fun _ => none) decode).fallback es k ?_
  exact ((z.substitute g).fixed q baseH (fun _ => none) es k decode h).trans
    (z.fixed q baseH (fun _ => none) es k decode h).symm
end Services.Network
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
