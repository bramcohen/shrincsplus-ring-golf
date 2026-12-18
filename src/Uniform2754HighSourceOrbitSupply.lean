import Uniform2754HighSourceOrbitQuote
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Twin
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 19000
set_option linter.constructorNameAsVariable false
variable {n : ℕ} (k : Fin 3) (i : ℕ) (hn : 3≤n) (hi : i<44) (y : Ticket)

def actual (W : Workbook k i y n) (x : Bucket 3) (v : Bool) : Ticket → Demands W.u W.C (n-3) :=
  bookedSide (x 2) k i hi y W.u W.C (forceChoice k i y W.u W.C W.t W.out (W.F x)) v

variable {J : Type} [Fintype J] (W : J → Workbook k i y n) (early : i<8)

def supply := ∀ x s b v z,0 < detached k i hn hi y s (fixedCut k i hi y s) x b v z →
    ∃ F : J → Parts,
      detached k i hn hi y s (fixedCut k i hi y s) x b v z ≤
        ∑ j,partialSum k i y (package k i y (W j) early) (F j) ∧
      ∀ j,availableRoutes s k y i (W j).u (W j).C (actual k i hi y (W j) x v z) x (orbitLeftover b) (F j)

def assemble (routes : supply k i hn hi y W early) :
    Twin.Producer k i hn hi y (fun j => package k i y (W j) early) where
  fees := fun j x v => bookedSide (x 2) k i hi y (W j).u (W j).C (afterChoice k i y (W j) x) v
  nn := by
    intro j x v z a d s e g l b
    exact mul_nonneg (indPos _) ((W j).nn x _ a d s e g l (orbitLeftover b))
  weight := fun j x => paired (x 2) k i hi y (W j).u (W j).C (afterChoice k i y (W j) x)
  supply := by
    intro x s b v z h
    obtain ⟨F,p,q⟩ := routes x s b v z h
    refine ⟨F,p,?_⟩
    intro j
    exact (activeBill k i hn hi y early s x b v z h (W j).u (W j).C
      (actual k i hi y (W j) x v) (F j)).mpr (q j)
#print axioms assemble
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
