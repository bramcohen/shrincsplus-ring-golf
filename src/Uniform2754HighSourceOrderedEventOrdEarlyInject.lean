import Uniform2754HighSourceOrderedEventOrdEarlyAddress
import Uniform2754HighSourceOrderedEventOrdEarlyRoutes

/-! Recover each nonzero route from the retained occurrence bits. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Arm
open Finset RunChain ForestMass ForestJoint Choice Shape
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {R : ℕ → Slice} {E : Field} {A W : Finset Pin}

def readBit (zs : List Shape) (i : ℕ) (p : List Bool) : Bool :=
  Shape.active (zs[i]?.getD off) p

def kept (R : ℕ → Slice) (W : Finset Pin) (l : List Arm) (i : ℕ) (p : List Bool) : Prop :=
  match l[i]? with
  | none => False
  | some a => address R W a.depth a.departure a.child p

theorem recover (ha : A ⊆ W) {l : List Arm} {us vs : List Shape}
    (hu : us ∈ routes l) (hv : vs ∈ routes l)
    (hcu : (outcome R E A l us).cost ≠ 0) (hcv : (outcome R E A l vs).cost ≠ 0)
    (he : ∀ i p, kept R W l i p → readBit us i p = readBit vs i p) : us = vs := by
  induction l generalizing us vs with
  | nil => simp [routes] at hu hv; exact hu.trans hv.symm
  | cons a l ih =>
    obtain ⟨⟨u,us⟩,hzu,rfl⟩ := mem_map.mp hu
    obtain ⟨⟨v,vs⟩,hzv,rfl⟩ := mem_map.mp hv
    obtain ⟨hu,hus⟩ := mem_product.mp hzu
    obtain ⟨hv,hvs⟩ := mem_product.mp hzv
    change (visit R E A u a.departure a.parent a.child).cost *
      (outcome R E A l us).cost ≠ 0 at hcu
    change (visit R E A v a.departure a.parent a.child).cost *
      (outcome R E A l vs).cost ≠ 0 at hcv
    obtain ⟨cu,cus⟩ := mul_ne_zero_iff.mp hcu
    obtain ⟨cv,cvs⟩ := mul_ne_zero_iff.mp hcv
    change u::us = v::vs
    exact congrArg₂ List.cons
      (code_injective ha hu hv cu cv (he 0))
      (ih hus hvs cus cvs fun i => he (i+1))

#print axioms recover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Arm
