import SignLogOwnerAtom2752

/-! See R2PacketReads2752.md and R2Packets2752.md. -/
noncomputable section
namespace Uniform2752.Reuse.Mask.LogRows
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 600

open ShrincsGolf
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel (Endpoint Atom)

attribute [local irreducible] Atom.query

theorem ring_pair_inj (p : Place) (r : Fin 2) (i : Fin 256) (d : Fin 8) (n : Fin 5) :
    Function.Injective (fun v : Endpoint × Endpoint => Atom.query p (.ring r i d n v.1 v.2)) := by
  rintro ⟨x,y⟩ ⟨a,b⟩ e
  have eq : Atom.ring r i d n x y = Atom.ring r i d n a b :=
    @Atom.query_inj p (.ring r i d n x y) (.ring r i d n a b) e
  cases eq
  rfl

theorem tip_pair_inj (p : Place) (i : Fin 64) :
    Function.Injective (fun v : Endpoint × Endpoint => Atom.query p (.tip i v.1 v.2)) := by
  rintro ⟨x,y⟩ ⟨a,b⟩ e
  have eq : Atom.tip i x y = Atom.tip i a b :=
    @Atom.query_inj p (.tip i x y) (.tip i a b) e
  cases eq
  rfl

#print axioms ring_pair_inj
#print axioms tip_pair_inj
end Uniform2752.Reuse.Mask.LogRows
end
