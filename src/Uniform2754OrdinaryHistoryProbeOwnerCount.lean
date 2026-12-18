import Uniform2754OrdinaryHistoryProbeOwnerLayout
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


omit [DecidableEq D] [DecidableEq F] in
theorem count (U : Finset D) (E F N W : Type) [Fintype E] [Fintype F] [Fintype W] [Fintype N]
    [DecidableEq E] [DecidableEq N] [DecidableEq W] (r : ℕ) :
    (rows U E F N W r).card = U.card.choose r * (Fintype.card E).descFactorial r *
      (Fintype.card N).descFactorial (Fintype.card D + (Fintype.card E - r)) *
      (Fintype.card W).descFactorial (Fintype.card F) := by
  apply Nat.le_antisymm
  · exact overlapBound U r _ (fun _ h => (mem_filter.mp h).2.1) (fun _ h => (mem_filter.mp h).2.2)
  rw [←layoutCount,←Fintype.card_coe]
  let f : All U E F N W r → ↥(rows U E F N W r) := fun p =>
    ⟨emit p.2,mem_filter.mpr ⟨mem_univ _,fun e d eq => by
      obtain ⟨h,rfl⟩ := (linked p.2 e d).mp eq
      exact (p.2.1 ⟨e,h⟩).property, by
        rw [shared]
        exact (mem_powersetCard.mp p.1.property).2⟩⟩
  apply Fintype.card_le_of_injective f
  rintro ⟨b,p⟩ ⟨c,q⟩ eq
  have e : emit p=emit q := congrArg Subtype.val eq
  have k : b=c := Subtype.ext ((shared p).symm.trans
    ((congrArg whereShared e).trans (shared q)))
  subst c
  rw [emitInj e]

#print axioms count
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
