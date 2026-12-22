import Uniform2754IncompleteD1AnchorPlan

namespace Uniform2754.D1.Fresh
open Finset

def selectedPrice (u : ℚ) (c q : ℕ) (anchors : List ℕ) (price : ℕ → ℚ) :=
  let p := bracket q anchors
  let top := price p.2 / basis u p.2 c
  basis u q c * (if p.1 = 0 then top else envelope c p.1 q p.2 (price p.1 / basis u p.1 c) top)

theorem selectedBound {u : ℚ} {c q : ℕ} {f : ℕ → ℚ} (shape : Shape c f)
    (hu : 1 < u) (hc : c ≤ q) (le : q ≤ 28) (anchors : List ℕ) (price : ℕ → ℚ)
    (checked : ∀ a ∈ 28::anchors, c ≤ a → basis u a c * f a ≤ price a) :
    basis u q c * f q ≤ selectedPrice u c q anchors price := by
  obtain ⟨lo,hi,left,right⟩ := bracketSpec q le anchors
  have high := checked _ right (hc.trans hi)
  unfold selectedPrice
  dsimp only
  split
  · exact priceUpper hu shape hc hi high
  · rename_i h
    apply priceBetween hu shape hc lo hi _ high
    exact fun cl _ => checked _ (List.mem_cons_of_mem 28 (left.resolve_left h)) cl

theorem selectedPopulation {I : Type} {s : Finset I} {w : I → Term}
    {u : ℚ} {c q : ℕ} (ok : ∀ i ∈ s, (w i).valid c)
    (hu : 1 < u) (hc : c ≤ q) (le : q ≤ 28) (anchors : List ℕ) (price : ℕ → ℚ)
    (checked : ∀ a ∈ 28::anchors, c ≤ a → population u c s w a ≤ price a) :
    population u c s w q ≤ selectedPrice u c q anchors price := by
  rw [populationFactor ok]
  apply selectedBound (populationShape ok) hu hc le
  intro a ha ca
  rw [←populationFactor ok]
  exact checked a ha ca

#print axioms selectedPopulation
end Uniform2754.D1.Fresh
