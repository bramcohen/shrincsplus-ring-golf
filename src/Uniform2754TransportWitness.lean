import Uniform2754TransportOrder
namespace Uniform2754.Menu.Transport
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 550

def preimage (v : Label) : Answer :=
  ⟨v.1.val + v.2.val * 2^128, by omega⟩

theorem label_preimage (v : Label) : label (preimage v) = v := by
  apply Prod.ext <;> apply Fin.ext <;> simp only [label,preimage] <;> omega

namespace Prefix
variable {D I S : Type} (t : Prefix D I S)
def entries (x : D → Label) := (t.trace x).2

def realize (x : D → Label) (tag : Read I → Label ⊕ D) : Table :=
  Function.extend (fun i : {r // r ∈ t.entries x} => t.cell x i.val)
    (fun i => preimage (evalTag x (tag i.val))) (fun _ => 0)

theorem realizes (x : D → Label) (tag : Read I → Label ⊕ D)
    (r : Read I) (h : r ∈ t.entries x) :
    label (t.realize x tag (t.cell x r)) = evalTag x (tag r) := by
  have inj : Function.Injective (fun i : {r // r ∈ t.entries x} => t.cell x i.val) := by
    intro i j e
    apply Subtype.ext
    have nd : ((t.entries x).map (t.keys x)).Nodup := once _ _ _ _ _ _ (by simp)
    exact List.inj_on_of_nodup_map nd i.property j.property (congrArg Fin.val e)
  exact (congrArg label (inj.extend_apply (fun i => preimage (evalTag x (tag i.val)))
    (fun _ => 0) ⟨r,h⟩)).trans (label_preimage _)

#print axioms realizes
end Prefix
end
end Uniform2754.Menu.Transport
