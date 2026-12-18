import FiniteAlphabet
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
attribute [local instance] records population

abbrev Atom := Vec × Prop
variable {q : ℕ} (α : Alphabet q)
attribute [local instance] Alphabet.finite

def atom (j : Fin q) (a : α.A j) : Atom := (α.G j a,α.F j a)
def emission (a : ∀ j, α.A j) : Fin q → Atom := fun j => atom α j (a j)
def atomMass (j : Fin q) (u : Atom) :=
  ∑ a : α.A j, if atom α j a=u then α.P j a else 0

theorem atomPos (j : Fin q) (u : Atom) : 0 ≤ atomMass α j u := by
  apply sum_nonneg
  intro a _
  split
  · exact α.nn j a
  · exact le_rfl

theorem atomsProduct (u : Fin q → Atom) :
    ∏ j, atomMass α j (u j) =
      ∑ a ∈ univ.filter (fun y => emission α y=u), measure α.P a := by
  unfold atomMass
  rw [Fintype.prod_sum (fun j a => if atom α j a = u j then α.P j a else 0),sum_filter]
  apply sum_congr rfl
  intro a _
  rw [allProduct]
  by_cases eq : emission α a = u
  · rw [if_pos (show ∀ j, atom α j (a j)=u j from congrFun eq),if_pos eq]
    rfl
  · rw [if_neg (show ¬∀ j, atom α j (a j)=u j from fun h => eq (funext h)),if_neg eq]

variable (t : Fin 14) (d k : ℕ)
def atomEffect (u : Fin q → Atom) :=
  if (univ.filter fun j => (u j).2).card=k
    then effect t d (vectorMax (fun j => (u j).1)) else 0

theorem atomMeasure (Y : Finset (Fin q → Atom)) (h : ∀ a, emission α a ∈ Y) :
    rowMass t d k α =
      ∑ u ∈ Y, (∏ j, atomMass α j (u j)) * atomEffect t d k u := by
  letI : ∀ j, Fintype (α.A j) := α.finite
  unfold rowMass
  rw [rankMeasure,←sum_fiberwise_of_maps_to (fun a _ => h a)]
  apply sum_congr rfl
  intro u _
  rw [atomsProduct,sum_mul]
  apply sum_congr rfl
  intro a ha
  rw [←(mem_filter.mp ha).2,atomEffect,outcome,ite_mul,mul_ite,zero_mul,mul_zero]
  rfl

theorem atomBound (β : Alphabet q)
    (dom : ∀ j u, atomMass α j u ≤ atomMass β j u) :
    rowMass t d k α ≤ rowMass t d k β := by
  letI : ∀ j, Fintype (α.A j) := α.finite
  letI : ∀ j, Fintype (β.A j) := β.finite
  let Y := univ.image (emission α) ∪ univ.image (emission β)
  rw [atomMeasure α t d k Y (fun a => mem_union_left _ (mem_image_of_mem _ (mem_univ a))),
      atomMeasure β t d k Y (fun a => mem_union_right _ (mem_image_of_mem _ (mem_univ a)))]
  apply sum_le_sum
  intro u _
  apply mul_le_mul_of_nonneg_right
  · exact prod_le_prod (fun j _ => atomPos _ _ _) (fun j _ => dom _ _)
  · unfold atomEffect
    split
    · exact jumpNN _ _
    · exact le_rfl

#print axioms atomBound
end
end Short2755.Primary.Trio.Track.Block
