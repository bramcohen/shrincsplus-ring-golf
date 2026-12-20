import Uniform2754IncompletePrefixDegreeTotal
import Uniform2754IncompletePrefixScalarInvoice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Stem.Layout

def repeatedUse (w : Outline → ℚ) (o : Outline) :=
  if o.pattern.degree = o.pattern.route.length then 0 else w o

theorem scalarCostNN (L h c : ℕ) {b : ℕ → Spot → ℚ} (nn : ∀ i z, 0 ≤ b i z)
    {p : ℚ} (hp : 0 ≤ p) (o : Outline) : 0 ≤ scalarCost L h c b p o := by
  unfold scalarCost
  refine mul_nonneg (by positivity) (List.prod_nonneg ?_)
  intro x hx
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
  exact add_nonneg hp (Grouped.ceilingNN _ nn _ _)

theorem mixedInvoice (m q L h c : ℕ) {S : Finset Outline} (sub : S ⊆ reduced m q L)
    {b d : ℕ → Spot → ℚ}
    (nb : ∀ i z, 0 ≤ b i z) (nd : ∀ i z, 0 ≤ d i z)
    (P : _root_.Uniform2754.IncompleteRows.Primary)
    (scalar : ∑ o ∈ S, repeatedUse (scalarCost L h c b P.p) o ≤ (P.scalar : ℚ))
    (degree : ∀ e ∈ range (q+1-c), degreeTotal m q L h c e d ≤ (P.degree e : ℚ)) :
    Nonempty (OutlineInvoice S q L h c P) := by
  refine ⟨⟨repeatedUse (scalarCost L h c b P.p),
    fun o e => singleUse (fun x => degreeCost L h c d x e) o,?_,?_,scalar,?_,?_⟩⟩
  · intro o _
    unfold repeatedUse
    split
    · exact le_rfl
    exact scalarCostNN L h c nb P.p.property o
  · intro o _ e _
    exact singleNN (degreeCostNN L h c e nd) o
  · intro e he
    refine (sum_le_sum_of_subset_of_nonneg sub (fun o _ _ => singleNN (degreeCostNN L h c e nd) o)).trans ?_
    exact (degreeSum m q L h c e nd).trans (degree e he)
  intro o _
  by_cases eq : o.pattern.degree = o.pattern.route.length
  · exact ⟨d,nd,Or.inl fun e _ => by simp [singleUse,eq]⟩
  exact ⟨b,nb,Or.inr (by simp [repeatedUse,eq])⟩

#print axioms mixedInvoice
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
