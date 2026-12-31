import Uniform2754TransportBottomDriverParse
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550
variable {K S : Type} (w : Layout K) (a : K → Accepted) (u : Setup K S)
 (released : K × Coord → Bool)
def unavailable (i : Half) : Source (marks a) Half → Option (K × Coord)
 | .fixed _ => none
 | .marked j slot =>
   if released j = false ∧ (slot i).val = (marks a j).a.selected then some j else none
def missing (f : Field) (i : Half) :=
 unavailable a released i ((w.build a u).fields f)
def firstMissing : Read Half → Option (K × Coord)
 | .unary p j i d x => w.missing a u released (.step p j i d) x
 | .half p i x y =>
   (w.missing a u released (.child p i false) x).or
    (w.missing a u released (.child p i true) y)
 | _ => none
variable [Fintype K] [DecidableEq K] (x : K × Coord → Label)
 (hx : x ∈ box (w.build a u).excluded)
include hx in
include hx in
end
end Uniform2754.Menu.Transport.QueueSite.Layout
