import SiblingTransfer
namespace Short2755.Primary.Trio.Track.Sibling
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank TrioCross
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
open Block
attribute [local instance] records population
attribute [local irreducible] edge lastBit roll token priceOne echo

variable (i : Fin 31) (x : Phys) (seven : Bool) (w : Kernel) (l : Lane) (d : Shifts 14)
def masked (S : Finset (Fin (load i))) :=
  (group i x l).filter fun a => pathStart x i a = S

theorem cardStart (a : Item i x) (ha : a ∈ group i x l) :
    (pathStart x i a).card = entry l := by
  rw [←(mem_filter.mp ha).2]
  change (pathStart x i a).card = (lane x (paths i x a) 0).input.k
  rw [Block.firstCount]
  rfl

theorem keyUnique (S : Finset (Fin (load i))) (A : Finset (Item i x))
    (sub : A ⊆ masked i x l S) (eq : agreed (blockKey i x) A 14) : A.card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  apply (labels i x).symm.injective
  apply faithful i x
  funext j
  change script x (paths i x a j) = script x (paths i x b j)
  apply cutUnique
  · apply Bool.eq_iff_iff.mpr
    rw [readStart,readStart,(mem_filter.mp (sub ha)).2,(mem_filter.mp (sub hb)).2]
  · exact fun t ht => congrFun (eq a ha b hb t ht) j


def atom (a : Item i x) (d : Shifts 14) :=
  (∏ j, priceOne x (paths i x a j) seven) * productTerm (factor i x (paths i x a)) 14 0 d

def localWeight (a : Item i x) (d : Shifts 14) (t : Fin 14) :=
  (∏ j, chunkPrice x (paths i x a j) seven t.val) *
    factor i x (paths i x a) t.val (d t).val

theorem localNN (a : Item i x) (d : Shifts 14) (t : Fin 14) : 0 ≤ localWeight i x seven a d t :=
  mul_nonneg (prod_nonneg fun _ _ => chunkNN _ _ _ _) (umean_nonneg fun _ => jumpNN _ _)

theorem factored (a : Item i x) (d : Shifts 14) :
    atom i x seven a d = binMass (load i) (pathStart x i a).card *
      ∏ t, localWeight i x seven a d t := by
  simp only [atom,splitPrice,localWeight,productTerm,zero_add]
  rw [prod_mul_distrib,startProduct,prod_comm (s:=univ (α:=Fin (load i))),mul_assoc,prod_mul_distrib]
def labelledFee (t : ℕ) (a : Item i x) := localWeight i x seven a d (stageAt t)
def chargesStage := ∀ S, oneStepBound (masked i x l S) (blockKey i x)
    (labelledFee i x seven d) (laneFee i seven w l d) 14

theorem fixedMask (hs : chargesStage i x seven w l d)
    (S : Finset (Fin (load i))) :
    (∑ a ∈ masked i x l S, atom i x seven a d) ≤
      binMass (load i) (entry l) * productTerm (boundFactor (load i) seven w l) 14 0 d := by
  have p := prefixProduct (masked i x l S) _ _ _ 14 (keyUnique i x l S) (hs S)
    (fun t _ a _ => localNN _ _ _ _ _ _) (fun t _ => feeNN _ _ _ _ _ _)
    14 0 rfl _ (Subset.refl _) (by intro a ha b hb u hu;omega)
  simp only [zero_add] at p
  have eq (a : Item i x) (ha : a ∈ masked i x l S) :
      atom i x seven a d = binMass (load i) (entry l) *
        ∏ t ∈ range 14, labelledFee i x seven d t a := by
    rw [factored,cardStart i x l a (mem_filter.mp ha).1,←Fin.prod_univ_eq_prod_range]
    simp only [labelledFee,atFin]
  rw [sum_congr rfl eq,←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by unfold binMass; positivity)
  refine le_trans p ?_
  rw [←Fin.prod_univ_eq_prod_range]
  simp only [laneFee,atFin,productTerm,zero_add,le_refl]

theorem perShift (hs : chargesStage i x seven w l d) :
    weights i x seven l d ≤ tableWeight i seven w l d := by
  let M := powersetCard (entry l) (univ : Finset (Fin (load i)))
  have mp : ∀ a ∈ group i x l, pathStart x i a ∈ M :=
    fun a h => mem_powersetCard.mpr ⟨subset_univ _,cardStart i x l a h⟩
  rw [weights,←sum_fiberwise_of_maps_to mp]
  refine le_trans (sum_le_sum (s:=M) (fun S _ => fixedMask i x seven w l d hs S)) ?_
  rw [sum_const,nsmul_eq_mul,tableWeight,startCount,mul_assoc]
  simp [M,card_powersetCard]


#print axioms perShift
end
end Short2755.Primary.Trio.Track.Sibling
