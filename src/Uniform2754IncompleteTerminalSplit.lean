import Uniform2754IncompleteTerminalLayout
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
variable {s u v : Finset (Fin n)} {m d : ℕ}

def splits (s u : Finset (Fin n)) (m d : ℕ) :=
  (s.powersetCard m).filter fun v => (v ∩ u).card = d

theorem splitSizes (h : v ∈ splits s u m d) :
    v ⊆ s ∧ v.card = m ∧ (v ∩ u).card = d ∧ (v \ u).card = m-d ∧
    (s \ v).card = s.card-m ∧ ((s \ v) ∩ u).card = (s ∩ u).card-d := by
  obtain ⟨a,b⟩ := mem_filter.mp h
  obtain ⟨c,e⟩ := mem_powersetCard.mp a
  have diff := card_sdiff_add_card_inter v u
  have eq : (s \ v) ∩ u = (s ∩ u) \ (v ∩ u) := by ext; simp; tauto
  have sub : v ∩ u ⊆ s ∩ u := inter_subset_inter c (Subset.refl _)
  exact ⟨c,e,b,by omega,by rw [card_sdiff_of_subset c,e],
    by rw [eq,card_sdiff_of_subset sub,b]⟩

theorem splitCount (s u : Finset (Fin n)) (m d : ℕ) :
    (splits s u m d).card ≤ (s ∩ u).card.choose d * (s \ u).card.choose (m-d) := by
  rw [←card_powersetCard,←card_powersetCard,←card_product]
  let f := fun v : Finset (Fin n) => (v ∩ u,v \ u)
  apply card_le_card_of_injOn f
  · intro v hv
    obtain ⟨inc,_,a,b,_⟩ := splitSizes hv
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_inter inc (Subset.refl _),a⟩,
      mem_powersetCard.mpr ⟨sdiff_subset_sdiff inc (Subset.refl _),b⟩⟩
  intro v _ w _ eq
  have a : v ∩ u = w ∩ u := congrArg Prod.fst eq
  have b : v \ u = w \ u := congrArg Prod.snd eq
  exact calc
    v = (v \ u) ∪ (v ∩ u) := (sdiff_union_inter v u).symm
    _ = w := by rw [a,b,sdiff_union_inter]

#print axioms splitCount
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
