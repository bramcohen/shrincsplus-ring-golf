import Uniform2754ImagesSelected
import Uniform2754ImagesCutoff
namespace Alias29.U2754.Images.Bank
open ShrincsGolf OracleComp OracleSpec
open Alias29.Images Alias29.Shortage
open Alias29.U2754.Digest (Place Answer)
open Uniform2754.Calls
open Uniform2754.Calls.Hypertree (TopTable Path)
open Finset BigOperators
noncomputable section
open scoped Classical
set_option maxHeartbeats 1750000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 35000
attribute [local irreducible] book tr Tree.root solve
set_option exponentiation.threshold 600

def word (x : Node) := (x.extractLsb' 0 128).toNat
def extractPair (p : Node × Node) : Pair :=
  if h : word p.1 < 131 * 2^120 ∧ word p.2 < 131 * 2^120 ∧
      word p.1 % 2^19 = word p.2 % 2^19 then
    ⟨⟨_,h.1⟩,⟨_,h.2.1⟩,h.2.2⟩
  else ⟨0,0,rfl⟩
def picked (t : TopTable) := extractPair ((solve t).getD (0,0))

theorem actualPair {sk : SecretKey} {c : Context} {v : Tree.Picked}
    (h : evalWithAnswerFn (Final.table c) (Tree.root sk) = some v) :
    (picked (topOf sk c)).left.val = (Tree.topWord v.pair.1).toNat ∧
    (picked (topOf sk c)).right.val = (Tree.topWord v.pair.2).toNat := by
  have ok := Tree.chosenFacts h
  unfold picked
  rw [chosen,h]
  change (extractPair (v.pair.1.val,v.pair.2.val)).left.val = _ ∧
    (extractPair (v.pair.1.val,v.pair.2.val)).right.val = _
  unfold extractPair
  split
  · exact ⟨rfl,rfl⟩
  next ne => exact (ne ok).elim

def fixedBuild (bases : Context → Answer → Place → Wire.Bases)
    (c : Context) (t : TopTable) : Setup :=
  ⟨mark (picked t),bases c,fun _ _ => Sharp.allowance,fun _ _ => le_rfl⟩

theorem targetBound (sk : SecretKey) (m : Message)
    (bases : Context → Answer → Place → Wire.Bases) (fallback : Context → Path) :
    (𝔼 c,R ^ singleCount sk m (2^26) (by decide) (Tree.seed128 sk)
      (fixedBuild bases) fallback c) < (2:ℝ)^16 :=
  oneTable sk m _ _ _ _ _
#print axioms actualPair
#print axioms targetBound
end
end Alias29.U2754.Images.Bank
