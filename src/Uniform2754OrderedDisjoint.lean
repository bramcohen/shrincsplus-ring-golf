import Uniform2754OrderedClip
import Uniform2754ChainRepairPhysicalPiece

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews
open Contacts Finset Batch Paired Return.OrbitBill
open OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

variable (k : Fin 3) {n : ℕ} (y : Ticket) (b : Bucket n)

theorem physicalUnique {i j : ℕ} {m r : Fin 9}
    (h : physicalEvent k i m y b) (g : physicalEvent k j r y b) :
    (i,m) = (j,r) := by
  have eq := firstUnique _ _ h.1.1.2 g.1.1.2
  subst j
  exact Prod.ext rfl (h.2.symm.trans g.2)

abbrev CellSet := Finset (ℕ × Fin 9)

def selectedEvent (s : CellSet) (P : ℕ × Fin 9 → Ticket → Bucket n → Prop)
    (y : Ticket) (b : Bucket n) :=
  ∃ z ∈ s, physicalEvent k z.1 z.2 y b ∧ P z y b

theorem unique_indicator (s : CellSet) (P : ℕ × Fin 9 → Ticket → Bucket n → Prop) :
    ∑ z ∈ s, Masks.ind (physicalEvent k z.1 z.2 y b ∧ P z y b) =
      Masks.ind (selectedEvent k s P y b) := by
  by_cases h : selectedEvent k s P y b
  · rw [show Masks.ind (selectedEvent k s P y b) = 1 from if_pos h]
    obtain ⟨z,hz,hp⟩ := h
    rw [sum_eq_single_of_mem z hz]
    · exact if_pos hp
    intro w _ ne
    exact if_neg fun he => ne (physicalUnique k y b he.1 hp.1)
  rw [show Masks.ind (selectedEvent k s P y b) = 0 from if_neg h]
  exact sum_eq_zero fun z hz => if_neg fun he => h ⟨z,hz,he⟩

private theorem mean_sum {A I : Type} [Fintype A] (s : Finset I) (f : A → I → ℚ) :
    avg (fun a => ∑ i ∈ s, f a i) = ∑ i ∈ s, avg (fun a => f a i) := by
  unfold avg
  rw [sum_comm,sum_div]

theorem jointCost (s : CellSet) (P : ℕ × Fin 9 → Ticket → Bucket n → Prop) :
    (∑ z ∈ s, Load.unitCap k * avg (fun x => probability (fun a : Bucket n =>
      physicalEvent k z.1 z.2 x a ∧ P z x a))) =
    Load.unitCap k * avg (fun x => probability (selectedEvent k s P x)) := by
  rw [← mul_sum]
  unfold probability
  simp_rw [← unique_indicator,mean_sum]

#print axioms jointCost
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews
