import Uniform2754OrdinaryHistoryProbeOwnerSplitLate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
variable {D G N W : Type} [DecidableEq G] [Fintype G]
  [Fintype D] [Fintype N] [Fintype W] [DecidableEq N] [DecidableEq W]

theorem splitSum (f : Full D G N W → ℚ) :
    (∑ x,f x) = ∑ B : Finset G,∑ y : Side D N W B,f (pack B y) := by
  have h : ∀ x ∈ (univ : Finset (Full D G N W)),fresh x ∈ univ := fun _ _ => mem_univ _
  rw [←sum_fiberwise_of_maps_to h]
  apply sum_congr rfl
  intro B _
  symm
  refine sum_bij (fun y _ => pack B y) (fun y _ =>
    mem_filter.mpr ⟨mem_univ _,freshPack _ _⟩) (fun _ _ _ _ eq => packInj _ eq) ?_ (fun _ _ => rfl)
  intro y hy
  have e := (mem_filter.mp hy).2
  subst B
  obtain ⟨x,hx⟩ := packSurj y
  exact ⟨x,mem_univ _,hx⟩

theorem decompose (f : Full D G N W → ℚ) :
    (∑ x,f x) =
    ∑ B : Finset G,∑ r ∈ range (Fintype.card D+1),
      ∑ y ∈ rows (univ : Finset D) (↥(Bᶜ)) (↥B) N W r,f (pack B y) := by
  rw [splitSum]
  apply sum_congr rfl
  intro B _
  have h : ∀ y ∈ (univ : Finset (Side D N W B)),(whereShared y).card ∈ range (Fintype.card D+1) :=
    fun y _ => mem_range.mpr (Nat.lt_succ_of_le ((earlyCount y).symm.le.trans (card_le_univ _)))
  rw [←sum_fiberwise_of_maps_to h]
  apply sum_congr rfl
  intro r _
  have e (y : Side D N W B) : mayShare univ y := fun _ _ _ => mem_univ _
  simp only [rows,e,true_and]

#print axioms decompose
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
