import LaneKey
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
attribute [local instance] records population

variable (i : Fin 31) (x : Phys) (seven : Bool) (w : Kernel) (l : Lane) (d : Shifts 14)

def stageAt (t : ℕ) : Fin 14 := ⟨t%14,Nat.mod_lt _ (by decide)⟩
def labelledFee (t : ℕ) (a : Item i x) := localWeight x seven i a d (stageAt t)
def laneFee (t : ℕ) := boundFactor (load i) seven w l t (d (stageAt t)).val
def chargesStage := ∀ S, oneStepBound (masked i x l S) (blockKey i x)
    (labelledFee i x seven d) (laneFee i seven w l d) 14

theorem atFin (j : Fin 14) : stageAt j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)

theorem fixedMask (hs : chargesStage i x seven w l d)
    (S : Finset (Fin (load i))) :
    (∑ a ∈ masked i x l S, actualWeight i x seven a d) ≤
      binMass (load i) (entry l) * productTerm (boundFactor (load i) seven w l) 14 0 d := by
  have p := prefixProduct (masked i x l S) _ _ _ 14 (keyUnique i x l S) (hs S)
    (fun t _ a _ => localNN _ _ _ _ _ _) (fun t _ => feeNN _ _ _ _ _ _)
    14 0 rfl _ (Subset.refl _) (by intro a ha b hb u hu;omega)
  simp only [zero_add] at p
  have eq (a : Item i x) (ha : a ∈ masked i x l S) :
      actualWeight i x seven a d = binMass (load i) (entry l) *
        ∏ t ∈ range 14, labelledFee i x seven d t a := by
    rw [factored,cardStart i x l a (mem_filter.mp ha).1,←Fin.prod_univ_eq_prod_range]
    simp only [labelledFee,atFin]
  rw [sum_congr rfl eq,←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by unfold binMass; positivity)
  refine le_trans p ?_
  rw [←Fin.prod_univ_eq_prod_range]
  simp only [laneFee,atFin,productTerm,zero_add,le_refl]

theorem perShift (hs : chargesStage i x seven w l d) :
    pathWeight i x seven l d ≤ tableWeight i seven w l d := by
  let M := powersetCard (entry l) (univ : Finset (Fin (load i)))
  have mp : ∀ a ∈ fibre i x l, pathStart x i a ∈ M :=
    fun a h => mem_powersetCard.mpr ⟨subset_univ _,cardStart i x l a h⟩
  rw [pathWeight,←sum_fiberwise_of_maps_to mp]
  refine le_trans (sum_le_sum (s:=M) (fun S _ => fixedMask i x seven w l d hs S)) ?_
  rw [sum_const,nsmul_eq_mul,tableWeight,startCount,mul_assoc]
  simp [M,card_powersetCard]

theorem laneLocal (last : ℕ → Curve) (hi : layer i=0) (nn : ∀ n j, 0 ≤ last n j)
    (hs : ∀ z, chargesStage i x seven w l z) :
    groupedBill i x last seven l ≤ charge (load i) seven w last l :=
  laneBound i x seven w l last hi nn (fun z => perShift i x seven w l z (hs z))

#print axioms laneLocal
end
end Short2755.Primary.Trio.Track.Block
