import Uniform2754OrdinaryHistoryDrawOwner
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
variable {X I : Type} {U : Finset X} {A : Finset I}

theorem countCover (L : I → Finset X) (W : I → ℚ)
    (cover : ∀ a ∈ U,∃ i ∈ A,a ∈ L i) (each : ∀ i ∈ A,((L i).card:ℚ) ≤ W i) :
    (U.card:ℚ) ≤ ∑ i ∈ A,W i := by
  let : DecidableEq X := Classical.typeDecidableEq X
  have sub : U ⊆ A.biUnion L := fun a ha => mem_biUnion.mpr (cover a ha)
  have h := (card_le_card sub).trans (card_biUnion_le (s:=A) (t:=L))
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_sum]
  exact sum_le_sum each

theorem unionInput {p : X → Path} {w : Path} (L : I → Finset X) (W : I → Bool → ℚ)
    (cover : ∀ a ∈ U,∃ i ∈ A,a ∈ L i) (each : ∀ i ∈ A,Input p w (L i) .pending (W i)) :
    Input p w U .pending (fun y => ∑ i ∈ A,W i y) := by
  refine ⟨Or.inl rfl,fun y => sum_nonneg (fun i hi => (each i hi).low _),?_,?_,?_,?_⟩
  · intro a ha
    obtain ⟨i,hi,mem⟩ := cover a ha
    exact (each i hi).start _ mem
  · intro r v z
    rw [mul_sum]
    refine countCover (fun i => Partial.pool p w (L i) r) _ ?_
      (fun i hi => (each i hi).runs r v z)
    intro a ha
    obtain ⟨mem,g⟩ := mem_filter.mp ha
    obtain ⟨i,hi,h⟩ := cover a mem
    exact ⟨i,hi,mem_filter.mpr ⟨h,g⟩⟩
  · intro y hy
    refine countCover (fun i => (L i).filter fun x => (p x).site 44=y) _ ?_
      (fun i hi => (each i hi).guard y hy)
    intro a ha
    obtain ⟨mem,g⟩ := mem_filter.mp ha
    obtain ⟨i,hi,h⟩ := cover a mem
    exact ⟨i,hi,mem_filter.mpr ⟨h,g⟩⟩
  intro e he
  rw [sum_mul]
  refine countCover (fun i => bandBox p w (L i) .dark (some e)) _ ?_
    (fun i hi => (each i hi).marks e he)
  intro a ha
  obtain ⟨mem,g⟩ := mem_filter.mp ha
  obtain ⟨m,v⟩ := mem_product.mp mem
  obtain ⟨i,hi,h⟩ := cover _ m
  exact ⟨i,hi,mem_filter.mpr ⟨mem_product.mpr ⟨h,v⟩,g⟩⟩

#print axioms unionInput
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
