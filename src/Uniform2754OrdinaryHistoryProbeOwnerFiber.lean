import Uniform2754OrdinaryHistoryProbeOwnerSupport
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


omit [Fintype D] [Fintype E] [Fintype F] [Fintype N] [Fintype W] [DecidableEq W] [DecidableEq N]
    [DecidableEq D] [DecidableEq F] [DecidableEq E] in
theorem extendInj (V : Finset N) : Function.Injective (extend (D:=D) (E:=E) (F:=F) (W:=W) V) := by
  intro x y e
  refine Prod.ext (Function.Embedding.ext fun i => Subtype.ext ?_) (Prod.ext
    (Function.Embedding.ext fun j => Subtype.ext ?_) (congrArg (fun a => a.2.2) e))
  · exact congrArg (fun a => a.1 i) e
  exact congrArg (fun a => a.2.1 j) e

omit [DecidableEq D] [DecidableEq F] in
theorem weighted (U : Finset D) (E F W : Type) [Fintype E] [Fintype F] [Fintype W]
    [DecidableEq E] [DecidableEq W] (r : ℕ) (g : Finset N → ℚ) :
    let m := Fintype.card D + (Fintype.card E - r)
    (∑ x ∈ rows U E F N W r, g (support x)) =
      ((U.card.choose r * (Fintype.card E).descFactorial r *
        m.factorial * (Fintype.card W).descFactorial (Fintype.card F) : ℕ) : ℚ) *
        ∑ V ∈ powersetCard m (univ : Finset N),g V := by
  intro m
  have card (x) (hx : x ∈ rows U E F N W r) : (support x).card=m := by
    rw [supportCard,(mem_filter.mp hx).2.2]
  have range : ∀ x ∈ rows U E F N W r,support x ∈ powersetCard m univ :=
    fun x hx => mem_powersetCard.mpr ⟨subset_univ _,card x hx⟩
  rw [←sum_fiberwise_of_maps_to range,mul_sum]
  apply sum_congr rfl
  intro V hv
  have c := (mem_powersetCard.mp hv).2
  have eq : ((rows U E F N W r).filter fun x => support x=V)=
      (rows U E F N W r).filter (fun x => support x ⊆ V) := by
    apply filter_congr
    intro x hx
    exact ⟨fun e => e.le,fun h => eq_of_subset_of_card_le h ((card x hx).trans c.symm).symm.le⟩
  rw [show (∑ x ∈ (rows U E F N W r).filter (fun x => support x=V),g (support x)) =
      ∑ _ ∈ (rows U E F N W r).filter (fun x => support x=V),g V from
        sum_congr rfl (fun _ h => congrArg g (mem_filter.mp h).2),
      sum_const,nsmul_eq_mul,eq,restrictRows,card_image_of_injective _ (extendInj V),
      count,Fintype.card_coe,c]
  simp only [m,Nat.descFactorial_self]

#print axioms weighted
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
