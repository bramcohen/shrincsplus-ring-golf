import TwinRates
namespace Short2755.Primary.Trio.Track.Sibling
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint (offset nextOffset)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

open Block
variable (seven : Bool) (t : Fin 14)
theorem symbolLe (a : Symbol) : symbolGrant t a ≤ ceilingVec t := by
  intro d
  rw [symbolGrant]
  split
  · rename_i z
    have b : ∀ u : Fin 14, row (slotAt u)=13 → 2 < width 16 u := by decide
    rw [ceilingVec,if_pos (show d.val < width 16 t by rw [z.2];exact b t z.1)]
  simp only [emit,ceilingVec]
  split
  · split
    · exact le_rfl
    split
    · exact topOK _ _ _
    · exact Nat.zero_le _
  · exact le_rfl

theorem mergedIn (q : ℕ) (a : Fin q → Symbol) :
    vectorMax (fun j => symbolGrant t (a j)) ∈ rowBox t := by
  apply mem_Iic.mpr
  intro d
  exact Finset.sup_le fun j _ => symbolLe t (a j) d

def tableRow (q k r n d : ℕ) :=
  ∑ u ∈ rowBox t, differenceAt (rowCDF seven t q k r n) u * effect t d u

variable {q : ℕ} (I M : Finset (Fin q))
theorem rowEquality (disj : Disjoint I M) (n d : ℕ) (x : Phys) :
    rowMass t d n (pulseAlphabet x seven t I M) = tableRow seven t q I.card M.card n d := by
  let G : Fin q → Symbol → Vec := fun _ => symbolGrant t
  let P := fun j => chargeSymbol seven t (role I M j)
  let F : Fin q → Symbol → Prop := fun _ => symbolFlag t
  have e : cdf (merge G) (outcome P F n) = rowCDF seven t q I.card M.card n :=
    (counted G P F n).trans (countThreshold seven t I M disj n)
  change rankKernel t d G P F n = _
  rw [rankKernel,tableRow,←e,←counted]
  exact fullIntegral t _ _ (mergedIn t q) d

#print axioms rowEquality
end
end Short2755.Primary.Trio.Track.Sibling
