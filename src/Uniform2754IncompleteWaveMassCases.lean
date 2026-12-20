import Uniform2754IncompleteWavePadCover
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
namespace EarlyCut
open Terminal
variable {P Q : Role → Prop} {price : ℚ}

theorem MassBound.restrict (h : MassBound P price) (sub : ∀ a, Q a → P a) :
    MassBound Q price := fun D mem => h D (fun a ha => sub a (mem a ha))

theorem massCases {ι : Type} (T : Finset ι) (p : ι → ℚ) (F : ι → Role → Prop)
    (pick : ∀ a, P a → ∃ i ∈ T, F i a)
    (cost : ∀ i ∈ T, MassBound (F i) (p i)) : MassBound P (∑ i ∈ T, p i) := by
  intro D h
  apply chargeCover D T roleMass p (fun a i => F i a)
    (fun _ _ => by unfold roleMass; positivity) (fun a ha => pick a (h a ha))
  intro i hi A _ ha
  exact cost i hi A ha

theorem massUnion {u v : ℚ} (h : MassBound P u) (g : MassBound Q v) :
    MassBound (fun a => P a ∨ Q a) (u+v) := by
  intro D mem
  rw [←sum_filter_add_sum_filter_not D P]
  apply add_le_add (h _ (fun _ ha => (mem_filter.mp ha).2))
  apply g
  intro a ha
  obtain ⟨d,no⟩ := mem_filter.mp ha
  exact (mem a d).resolve_left no

#print axioms massCases
#print axioms massUnion
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
