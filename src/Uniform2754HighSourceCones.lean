import Uniform2754HighSourcePrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
variable (k : Fin 3) (n : ℕ) (x : Ticket) (i h : ℕ)

def blocksSite (z : ℤ) (y : Ticket) :=
  (firstFrame k x i).blocked (Event.tapes k (fun _ : Unit => y)) (i+1) h z

def siteRule (z : ℤ) : Rule (fun b : Bucket n =>
    (firstFrame k x i).blocked (Event.tapes k b) (i+1) h z) :=
  (request n (blocksSite k x i h z)).applyIff (by
    intro b
    constructor
    · rintro ⟨a,j,l,u,_,p,t⟩
      exact ⟨j,l,u,a,p,t⟩
    rintro ⟨j,l,u,a,p,t⟩
    exact ⟨a,j,l,u,(),p,t⟩)

def coverRule : Rule (fun b : Bucket n => completeAt k b x i h) :=
  (Rule.every (Ico 0 (size h)).toList _ (siteRule k n x i h)).applyIff (by
    intro b
    simp only [completeAt,mem_toList,mem_Ico]
    exact ⟨fun f z l r => f z ⟨l,r⟩,fun f z g => f z g.1 g.2⟩)

def wholeRule (hi : i<44) : Rule (fun b : Bucket n => whole i h k n b x) :=
  (deepRule k n x i hi).both (coverRule k n x i h)

def partialRule (hi : i<44) : Rule (fun b : Bucket n => partialAt i h k n b x) :=
  (deepRule k n x i hi).both (coverRule k n x i h).flip

theorem fullPrices (hi : i<44) :
    occurrenceCost (deepAt i) k n = Load.unitCap k * avg (fun y =>
      priceBoxes (wholeRule k n y i h hi).yes + priceBoxes (partialRule k n y i h hi).yes) := by
  rw [partition k n i h,targetCost,targetCost,←mul_add,←avgPlus]
  apply congrArg (fun f => Load.unitCap k * avg f)
  funext y
  exact congrArg₂ (· + ·) (wholeRule k n y i h hi).pass.total
    (partialRule k n y i h hi).pass.total
#print axioms fullPrices
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
