import Uniform2754CompleteResidueRenew
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000

namespace Coins.Density
open Coins.Account Paired Wide.Repair.Hybrid
open PhysicalRanks
variable {n s B : ℕ} {c : Fin n → Account} {g : Fin n → List Act}
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Projected


/-- Count the direction strings reaching a target displacement from a
fixed prefix and with a fixed suffix. -/
theorem targetCopies {b : ℕ} (hb : b ≤ s) (hs : s ≤ 46) (t : Tape) (U : Finset Tape)
    (front : ∀ r ∈ U, ∀ i < b, bitAt r i = bitAt t i)
    (site : ∀ r ∈ U, (goal B r).site b = (goal B t).site b)
    (tail : ∀ r ∈ U, ∀ i : Fin (46-s), r ⟨i.val,by omega⟩ = t ⟨i.val,by omega⟩)
    (y : Site) :
    (U.filter fun r => displacement s B r t = y).card ≤ ceiling (2^(s-b)) := by
  let R := fun r => Reentry.read (goal B r) b (s-b)
  refine le_trans ?_ (fiberCap ((goal B t).site b).val (s-b) (y+(goal B t).site s).val)
  apply card_le_card_of_injOn R
  · intro r hr
    obtain ⟨mem,e⟩ := mem_filter.mp hr
    have last : (goal B r).site s = y + (goal B t).site s := sub_eq_iff_eq_add.mp e
    have pos := Reentry.position (goal B r) b (s-b)
    rw [Nat.add_sub_of_le hb,site r mem,last] at pos
    exact mem_filter.mpr ⟨mem_univ _,pos.symm⟩
  intro r hr u hu eq
  have mr := (mem_filter.mp hr).1
  have mu := (mem_filter.mp hu).1
  funext i
  by_cases a : i.val < 46-s
  · exact (tail r mr ⟨i.val,a⟩).trans (tail u mu ⟨i.val,a⟩).symm
  rw [← bitRound i r,← bitRound i u]
  by_cases h : 45-i.val < b
  · exact (front r mr _ h).trans (front u mu _ h).symm
  have m := congrFun eq ⟨45-i.val-b,by omega⟩
  change bitAt r (b+(45-i.val-b)) = bitAt u (b+(45-i.val-b)) at m
  rw [Nat.add_sub_of_le (by omega : b ≤ 45-i.val)] at m
  exact m

#print axioms targetCopies
end Coins.Density
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
