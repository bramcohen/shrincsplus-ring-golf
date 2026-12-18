import Uniform2754OrdinaryHistoryProbeOwnerActive
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
open Reentry.Partial.Flex.Wide.History2754.Witness.Repeated.Overlap
variable {D E F N W : Type} [Fintype D] [Fintype E] [Fintype F] [Fintype N] [Fintype W]
  [DecidableEq D] [DecidableEq E] [DecidableEq F] [DecidableEq N] [DecidableEq W]
  {U : Finset D} {B : Finset E} {r : ℕ}


def earlyShared (x : Owners D E F N W) : Finset D :=
  univ.filter fun d => ∃ e,x.2.1 e=x.1 d

omit [Fintype F] [Fintype N] [Fintype W] [DecidableEq D] [DecidableEq E] [DecidableEq F]
    [DecidableEq W] in
theorem earlyCount (x : Owners D E F N W) : (earlyShared x).card = (whereShared x).card := by
  have key : (earlyShared x).image x.1 = (whereShared x).image x.2.1 := by
    ext i
    simp only [mem_image,earlyShared,whereShared,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨d,⟨e,k⟩,rfl⟩
      exact ⟨e,⟨d,k⟩,k⟩
    rintro ⟨e,⟨d,k⟩,rfl⟩
    exact ⟨d,⟨e,k⟩,k.symm⟩
  exact (card_image_of_injective _ x.1.injective).symm.trans
    ((congrArg card key).trans (card_image_of_injective _ x.2.1.injective))

omit [Fintype F] [Fintype N] [Fintype W] [DecidableEq D] [DecidableEq E] [DecidableEq F]
    [DecidableEq W] in
theorem earlyMay (x : Owners D E F N W) : earlyShared x ⊆ U ↔ mayShare U x := by
  constructor
  · exact fun h e d eq => h (mem_filter.mpr ⟨mem_univ _,e,eq⟩)
  intro h d hd
  obtain ⟨e,eq⟩ := (mem_filter.mp hd).2
  exact h e d eq

theorem fullRows (r : ℕ) :
    ((rows (univ : Finset D) E F N W r).filter fun x => earlyShared x ⊆ U) = rows U E F N W r := by
  ext x
  change x ∈ (rows (univ : Finset D) E F N W r).filter _ ↔ _
  rw [mem_filter,earlyMay]
  have h : mayShare univ x := fun _ _ _ => mem_univ _
  rw [rows,rows,mem_filter,mem_filter]
  simp only [mem_univ,h,true_and,and_comm]

#print axioms earlyCount
#print axioms fullRows
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
