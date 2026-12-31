import Uniform2754TransportQueueSiteLaw
import Uniform2754TransportVariants
import Uniform2754TransportQueueSiteAnswers
import Uniform2754TransportQueueSiteSearch
import Uniform2754TransportQueueSiteTrial
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Search
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 550
abbrev Location := Position × Fin 64
def everywhere : Layout Location :=
 ⟨Prod.fst,Prod.snd,fun _ _ => Prod.ext⟩
def operands (T : Table) (base : Base) : Port Location → Half → Label
 | .q j b c d, i => (everywhere.qchain T base j b c).atDegree (d.val+1) i.1
 | .h j b d, p => (everywhere.hchain T base j b).atDegree (d.val+1) p
 | .pair j b c, i => (everywhere.qchain T base j b c).atDegree 0 i.1
 | .top j b, p => (everywhere.hchain T base j b).atDegree 0 p
def fallback (T : Table) (base : Base) :=
 Function.extend everywhere.field (operands T base) (fun _ _ => (0,0))
variable {K S : Type} (w : Layout K)
def location (k : K) : Location := (w.pos k,w.owner k)
def outside (j : Location) : Prop := ∀ k, j ≠ w.location k
variable (a : K → Accepted) (u : Setup K S)
variable (T : Table) (base : Base)
def publicValue (r : Read Half) (v : Label) : Label :=
 match r with
 | .owner .. => truncate v
 | _ => v
variable [Fintype K] [DecidableEq K]
end
end Uniform2754.Menu.Transport.QueueSite.Layout
