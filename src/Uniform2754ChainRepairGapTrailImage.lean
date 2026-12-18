import Uniform2754ChainRepairGapTrailPot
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


namespace Forest.Walk
theorem imagePrice {A B : Type} [DecidableEq A] [DecidableEq B] (T : Finset A) (f : A → B) (V : B → ℚ)
    (nn : ∀ a∈T,0 ≤ V (f a)) :
    ∑ b∈T.image f,V b ≤ ∑ a∈T,V (f a) := by
  conv_rhs => rw [←sum_fiberwise_of_maps_to (fun a h => mem_image_of_mem f h :
    ∀ a∈T,f a∈T.image f)]
  apply sum_le_sum
  intro b h
  obtain ⟨a,m,rfl⟩ := mem_image.mp h
  exact single_le_sum (fun j hj => nn j (mem_filter.mp hj).1) (mem_filter.mpr ⟨m,rfl⟩)

theorem walkNN {D : Band Tile} {g stop l r : ℤ} {U : Finset Tile}
    {p : Tile → ℚ} {V : ℤ → ℤ → ℚ} (f : Admits D U g stop p V)
    {xs : List Tile} (t : D.Trail g stop l r xs) : 0 ≤ charge p xs := by
  induction t with
  | done => simp [charge]
  | take h _ _ ih =>
    rw [charge,List.map_cons,List.prod_cons]
    exact mul_nonneg (f.positive _ (f.contains _ h.1)) ih

#print axioms imagePrice
end Forest.Walk
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

