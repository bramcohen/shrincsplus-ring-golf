import Uniform2754ChainRepairReserve
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins

variable {A U : Finset (Fin n)} {r : Fin n → Run} {E : ℕ → ℕ → ℚ}
    {Y : Wide.Repair.Offer (Fin n)}

theorem boundedReserve (s : ℕ) (h : covers n E) (m : r∈traces A)
    (d : Disjoint A (marksOf Y)) (u : A ∪ marksOf Y ⊆ U)
    (D : Finset (Finset (Fin n))) (ok : ∀ T∈D,T ∪ (A ∪ marksOf Y)=U) :
    (∑ T∈D,floorCost s Y r T * terminalFee T (final r) E) ≤
    shares A r * backstop s A.card (final r).card U.card Y E := by
  let P := D.filter (fun T => final r ⊆ T)
  let f (T : Finset (Fin n)) := (T ∩ marksOf Y,T ∩ (A \ final r))
  let g (b : Finset (Fin n) × Finset (Fin n)) := joinSet U A (marksOf Y) (final r) b.1 b.2
  let cost (T) := floorCost s Y r T * terminalFee T (final r) E
  have keep : (∑ T∈D,cost T)=∑ T∈P,cost T := by
    apply Eq.symm
    refine sum_subset (filter_subset _ _) ?_
    intro T t a
    have b : ¬final r⊆T := fun p => a (mem_filter.mpr ⟨t,p⟩)
    simp only [cost,terminalFee,if_neg b,mul_zero]
  have e (T) (t : T∈P) : T=g (f T) :=
    cohort (mem_filter.mp t).2 (ok _ (mem_filter.mp t).1)
  have inj : Set.InjOn f ↑P := fun T v W w z =>
    (e T v).trans ((congrArg g z).trans (e W w).symm)
  have sub : P.image f ⊆ (marksOf Y).powerset ×ˢ (A \ final r).powerset := by
    intro b m
    obtain ⟨T,_,rfl⟩ := mem_image.mp m
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩
  refine le_trans ?_ (fullReserve s h m d u)
  calc
    _ = ∑ b∈P.image f,cost (g b) := by
      rw [sum_image inj,keep]
      exact sum_congr rfl fun T a => congrArg cost (e T a)
    _ ≤ ∑ b∈(marksOf Y).powerset ×ˢ (A \ final r).powerset,cost (g b) :=
      sum_le_sum_of_subset_of_nonneg sub fun _ _ _ =>
        mul_nonneg (costLow _ _ _ _) (terminalNN h _ _)
    _ = _ := sum_product _ _ _
#print axioms boundedReserve
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

