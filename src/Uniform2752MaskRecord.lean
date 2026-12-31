import Uniform2752FinalPTops2752
namespace Uniform2752.Reuse.Mask
open Alias29.Shortage Alias29.Shortage.Keys
open ShrincsGolf Finset
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 40000
variable {D : Finset Query}
def readCells (L : Layout D) : Set D :=
 {d | (∃ t, d ∈ L.top.F t) ∨ (∃ s, d ∈ L.suffix.F s) ∨ (∃ b, d ∈ L.branch.F b) ∨
   (∃ p, d ∈ L.leaf.F p)}
variable {K : Type} (keyRec : SecretKey → K)
 (Ut : K → UpperRow (layoutDeep D).top (upperHiTop (layoutDeep D)))
 (Us : K → UpperRow (layoutDeep D).suffix (upperHiSuffix (layoutDeep D)))
 (Ub : K → UpperRow (layoutDeep D).branch (upperHiBranch (layoutDeep D)))
 (Uo : K → OwnerRow (layoutDeep D))
def W2752rec : Alias29.U2754.Images.RawTable → SecretKey → Witness D :=
 W2752 (fun _ sk => Ut (keyRec sk)) (fun _ sk => Us (keyRec sk)) (fun _ sk => Ub (keyRec sk))
  (fun _ sk => Uo (keyRec sk))
structure RecordMap (D : Finset Query) (K B : Type) (keyRec : SecretKey → K) where
 recB : Alias29.U2754.Images.RawTable × Seed D → B
 rec_key : ∀ z z', recB z = recB z' → keyRec z.2.1 = keyRec z'.2.1
 rec_cells : ∀ z z', recB z = recB z' → ∀ d ∈ readCells (layoutDeep D), z.2.2 d = z'.2.2 d
end
end Uniform2752.Reuse.Mask
