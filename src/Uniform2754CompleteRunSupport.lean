import Uniform2754CarrierWordBound
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
namespace Coins.Account.CarrierFinite
open Colors Rolling CarrierSupply CarrierAccept PhysicalRanks Wide.Repair.Hybrid
variable {n g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census} {σ : CarrierAccept.Shape}

def choicesFor (c : Bool) := runList4.filter fun r => (r.atSlot 0).central = c

theorem participant_choice {x : Colors.Chart n} (h : x.real g q f d M z)
    (i : Fin n) (hi : i ∈ participants x.run) :
    x.run i ∈ choicesFor (decide (z i = .centered)) := by
  obtain ⟨b,⟨u,rfl,v,rfl⟩,rfl⟩ := h
  change i ∈ participants u.run at hi
  have m := Fintype.mem_piFinset.mp v.1 i
  rw [if_pos hi] at m
  refine mem_filter.mpr ⟨m,?_⟩
  change ((u.run i).atSlot 0).central = decide
    ((u.kinds g d i).advances (decide (d=32)) (u.next i) = .centered)
  simp only [(stepLaws (u.kinds g d i) (u.next i) (decide (d=32))).1]
  have ne := (mem_filter.mp hi).2
  simp only [Leg.kinds,view,if_neg ne]
  cases ((u.run i).atSlot 0).central <;> cases ((u.run i).atSlot 3).live <;> decide

theorem ribbon_choices {x : Colors.Chart n} (h : x.real g q f d M z) :
    (∀ r ∈ (anon z x).strip.centers, r ∈ choicesFor true) ∧
    (∀ r ∈ (anon z x).strip.fresh, r ∈ choicesFor false) := by
  constructor
  · intro r hr
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp hr
    have hi : i ∈ find z .centered := by simpa using m
    have u := participant_choice h i (by rw [participants_eq h]; exact mem_union_left _ hi)
    simpa only [(mem_filter.mp hi).2,decide_true] using u
  intro r hr
  obtain ⟨i,m,rfl⟩ := List.mem_map.mp hr
  have hi : i ∈ x.new z := by simpa using m
  have u := participant_choice h i (by rw [participants_eq h];exact mem_union_right _ hi)
  simpa [(mem_filter.mp (mem_inter.mp hi).1).2] using u

#print axioms ribbon_choices

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
