import Uniform2754IncompleteTerminalStageSets
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
abbrev FoldState := _root_.Uniform2754.IncompleteEndFold.End
variable {K S V H U : Finset (Fin n)}

def endState (K S U : Finset (Fin n)) : FoldState := ⟨K.card,S.card,(S ∩ U).card⟩

abbrev StepIndex := ℕ × (Σ _ : ℕ, ℕ × ℕ × ℕ × ℕ)

def indices (cap : ℕ) (s : FoldState) : Finset StepIndex :=
  range 16 ×ˢ ((range (cap-s.k+1)).sigma fun v => range (v+s.k+1) ×ˢ
    range (s.h+1) ×ˢ range (s.r+1) ×ˢ range (s.r+1))

def allowedStep (cap : ℕ) (s : FoldState) (n i h r d : ℕ) :=
  s.k ≤ cap ∧ n+h ≤ s.h ∧ r+d ≤ s.r ∧ s.h-n-h+s.k+n ≤ cap ∧ i ≤ n+s.k

theorem limits (small : n ≤ 28) (dis : Disjoint K S) (a : V ⊆ S) (b : H ⊆ S \ V)
    (U : Finset (Fin n)) {M I : ℕ} (mask : M < 16) (live : I ≤ V.card + K.card) :
    (M,⟨V.card,I,H.card,(V ∩ U).card,(H ∩ U).card⟩) ∈ indices 28 (endState K S U) ∧
    allowedStep 28 (endState K S U) V.card I H.card (V ∩ U).card (H ∩ U).card := by
  have total : K.card + S.card ≤ 28 := by
    rw [←card_union_of_disjoint dis]
    exact (card_le_univ _).trans (by simpa using small)
  have sub : V ∪ H ⊆ S := union_subset a (b.trans sdiff_subset)
  have sep : Disjoint V H := disjoint_sdiff.mono_right b
  have sz := card_le_card sub
  have marked := card_le_card (inter_subset_inter sub (Subset.refl U))
  rw [card_union_of_disjoint sep] at sz
  rw [union_inter_distrib_right,card_union_of_disjoint
    (sep.mono inter_subset_left inter_subset_left)] at marked
  simp only [indices,endState,allowedStep,mem_sigma,mem_product,mem_range]
  omega

theorem splitRest (a : V ⊆ S) (b : H ⊆ S \ V) (U : Finset (Fin n)) :
    ((S \ V) \ H).card = S.card - V.card - H.card ∧
    (((S \ V) \ H) ∩ U).card = (S ∩ U).card - (V ∩ U).card - (H ∩ U).card := by
  have first := splitSizes (s:=S) (u:=U) (m:=V.card) (d:=(V ∩ U).card)
    (v:=V) (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨a,rfl⟩,rfl⟩)
  have next := splitSizes (s:=S \ V) (u:=U) (m:=H.card) (d:=(H ∩ U).card)
    (v:=H) (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨b,rfl⟩,rfl⟩)
  rw [next.2.2.2.2.1,next.2.2.2.2.2,first.2.2.2.2.1,first.2.2.2.2.2]
  exact ⟨rfl,rfl⟩

#print axioms limits
#print axioms splitRest
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
