import Uniform2754IncompletePrefixFiber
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
namespace Stem
variable {p : Fin q → Spot → ℚ}

theorem fresh (nn : ∀ i z, 0 ≤ p i z) (T : Finset (Fin q)) (s : Finset Spot) :
    restrictedBill p T s ≤ ∏ z : ↥s, ∑ i ∈ T, p i z.val := by
  let f (b : ↥s ↪ Fin q) := fun z => b z
  have sub : (choices T s).image f ⊆ Fintype.piFinset (fun _ : ↥s => T) := by
    intro u hu
    obtain ⟨b,m,rfl⟩ := mem_image.mp hu
    exact Fintype.mem_piFinset.mpr (mem_filter.mp m).2
  have inj : Function.Injective f := fun _ _ eq => DFunLike.ext _ _ (congrFun eq)
  rw [prod_univ_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => prod_nonneg fun _ _ => nn _ _))
  rw [sum_image inj.injOn]
  exact le_rfl

theorem freshCap (nn : ∀ i z, 0 ≤ p i z) (T : Finset (Fin q)) (s : Finset Spot) {a : ℚ}
    (cap : ∀ z ∈ s, ∑ i ∈ T, p i z ≤ a) :
    restrictedBill p T s ≤ a^s.card := by
  refine (fresh nn T s).trans ?_
  have le := prod_le_prod (s:=univ) (fun (z : ↥s) _ => sum_nonneg fun i (_ : i ∈ T) => nn i z.val)
    (fun (z : ↥s) _ => cap z.val z.property)
  simpa only [prod_const,card_univ,Fintype.card_coe] using le

#print axioms freshCap
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
