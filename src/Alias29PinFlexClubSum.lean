import Alias29PinFlexEntry
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}

variable {i j : ℕ} {M : ℚ} {U : Finset X} {D : Finset ℤ}
theorem Club.total (h : Club p w U i j M)
    (cover : ∀ a ∈ U, ∃ x ∈ D,(p a).site (i+1+j)=target (frame w i) j x) :
    (U.card:ℚ) ≤ D.card * M := by
  letI : DecidableEq X := Classical.decEq _
  let V := fun x => U.filter fun a => (p a).site (i+1+j)=target (frame w i) j x
  have sub : U ⊆ D.biUnion V := by
    intro a ha
    obtain ⟨x,hx,k⟩ := cover a ha
    exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨ha,k⟩⟩
  have z := (card_le_card sub).trans (card_biUnion_le (s:=D) (t:=V))
  refine (Nat.cast_le.mpr z).trans ?_
  rw [Nat.cast_sum,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro x _
  exact sparseCount (h.one (V x) (filter_subset _ _) (fun _ ha _ hb =>
    (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))
theorem Club.ticket (h : Club p w U i j M) (l : 26 ≤ i)
    (cover : ∀ a ∈ U, ∃ x ∈ D,(p a).site (i+1+j)=target (frame w i) j x) :
    Input p w U .pending (fun b => if b then reused i j M else D.card*M) :=
  h.entry l (h.total cover)
#print axioms Club.ticket

end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
