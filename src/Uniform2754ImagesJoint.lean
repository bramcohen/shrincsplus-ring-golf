import Uniform2754ImagesFill
import Uniform2754ImagesSeparate
namespace Alias29.U2754.Images
open Uniform2754.Calls ShrincsGolf
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 35000
set_option exponentiation.threshold 600

abbrev Used := {k : Wire.Packet // occupied k}
variable (seed : BitVec 128) (D : Finset Query) (cover : ∀ a,request seed a ∈ D)
    (reads : ∀ k : Used, physicalQuery k.val ∈ D)

def useAt : Used ↪ ↥D where
  toFun k := ⟨physicalQuery k.val,reads k⟩
  inj' := by
    intro x y h
    have eq : physicalQuery x.val = physicalQuery y.val := congrArg Subtype.val h
    exact Subtype.ext (Fin.ext (congrArg (fun q : Query => q.2.toNat) eq))

theorem joint_law :
    Fair (fun h : ↥D → BitVec 256 =>
      (gather (h ∘ select seed D cover),h ∘ useAt D reads)) := by
  intro F
  refine Eq.trans ((install_law seed D cover)
    (fun h => F (gather (h ∘ select seed D cover),h ∘ useAt D reads))).symm ?_
  have law := Fair.prod (Fair.equiv (Equiv.refl RawTable))
    (Fair.restrict (V:=BitVec 256) (useAt D reads))
  refine Eq.trans ?_ (law F)
  apply Finset.expect_congr rfl
  intro p _
  have e : install seed D cover p.1 p.2 ∘ useAt D reads = p.2 ∘ useAt D reads :=
    funext fun k => untouched seed D cover p.1 p.2 _ (fun a => separate seed a k.property)
  rw [read_installed,e]
  rfl

#print axioms joint_law
end
end Alias29.U2754.Images
