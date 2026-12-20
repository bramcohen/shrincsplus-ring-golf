import Uniform2754IncompletePrefixRemaining
import Uniform2754IncompletePrefixFlagInj
import Uniform2754IncompletePrefixFlagExpansion
import Uniform2754IncompletePrefixMixedInvoice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Stem.Layout
variable {l : List Spot} {s : Finset Spot}

theorem flagTermNN {F G : Spot → ℚ} (hF : ∀ z, 0 ≤ F z) (hG : ∀ z, 0 ≤ G z)
    (t s : Finset Spot) : 0 ≤ flagTerm F G finishFee ∅ t s := by
  unfold flagTerm finishSet
  refine mul_nonneg (mul_nonneg (prod_nonneg fun z _ => hF z) (prod_nonneg fun z _ => hG z)) ?_
  split
  · exact finishNN _
  exact le_rfl

theorem flagPrice (ok : GapEdges.legal l s) (pair : paired l s) (nd : l.Nodup)
    {o : Outline} (eq : o.pattern = returnCode l s)
    (perm : (finalSpots o).Perm (GapEdges.survivors l s))
    (L h c : ℕ) {b : ℕ → Spot → ℚ} (nn : ∀ i z, 0 ≤ b i z)
    {p : ℚ} (hp : 0 < p) :
    repeatedUse (scalarCost L h c b p) o ≤
      flagTerm (fun z => p + siteBound L h c b o.start z)
        (markedFee p (siteBound L h c b o.start)) finishFee ∅ l.toFinset (chosen l s) := by
  let B := siteBound L h c b o.start
  have hb (z) : 0 ≤ B z := Grouped.ceilingNN _ nn _ _
  have pos (z) := add_nonneg hp.le (hb z)
  rw [repeatedUse]
  split
  · exact flagTermNN pos (markedNN hp hb) _ _
  rename_i diff
  have ne : s.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro empty
    subst s
    exact diff (by simp [eq,returnCode,List.toFinset_card_of_nodup nd])
  have finish : finishSet finishFee ∅ (chosen l s) = 1 := by
    rw [finishSet,if_pos ⟨flagInj ok pair,disjoint_empty_left _⟩,empty_union,finishFee,
      if_pos (flagBalance ok ne)]
  rw [flagTerm,finish,mul_one]
  change (1/2:ℚ)^o.pattern.bits * ((finalSpots o).map fun z => p + B z).prod ≤ _
  rw [remaining ok nd perm,eq,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (chosenFee ok pair hp hb) (prod_nonneg fun z _ => pos z)

#print axioms flagPrice
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
