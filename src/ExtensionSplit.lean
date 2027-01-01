import LatestWide
import LatePairs
namespace Short2755.Primary.TrioCross.Extensions
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open Trio.Joint (encode)

-- Permanent equality of the last 30 bits and a common site at 14.
-- The tail starts after the first four origin bits and fourteen ring steps.
def together (p q : Phys) : Prop :=
  (encode p).val % 2^30 = (encode q).val % 2^30 ∧
  (encode p).val / 2^30 % 2049 = (encode q).val / 2^30 % 2049

-- A shared origin and the first 37 steps, but different by depth 43.
def late (p q : Phys) : Prop :=
  (encode p).val / 128 = (encode q).val / 128 ∧ frontKey 2 p ≠ frontKey 2 q

theorem exclusive (p q : Phys) (h : together p q) (k : late p q) : False := by
  obtain ⟨a,_⟩ := h
  obtain ⟨b,c⟩ := k
  have e : p = q := Trio.Joint.encodeInj (Fin.ext (by omega))
  exact c (congrArg _ e)

variable (i : Fin 31) (B : Helpers i) (R : Matrix (load i))
def part (P : Phys → Phys → Prop) :=
  ∑ p, ∑ q, if frontKey 2 p ≠ frontKey 2 q ∧ P p q then exactTerm lawTrim i B R p q else 0

def rest :=
  if relay 4 0 B then 0 else part i B R (fun p q => ¬together p q ∧ ¬late p q)

theorem splitPairs :
    fullEarlier lawTrim i B R = part i B R together + part i B R late +
      part i B R (fun p q => ¬together p q ∧ ¬late p q) := by
  unfold fullEarlier part
  simp only [←sum_add_distrib]
  refine sum_congr rfl (fun p _ => sum_congr rfl (fun q _ => ?_))
  by_cases h : together p q
  · have k : ¬late p q := exclusive p q h
    by_cases e : frontKey 2 p = frontKey 2 q <;> simp [e,h,k]
  by_cases k : late p q <;> by_cases e : frontKey 2 p = frontKey 2 q <;> simp [e,h,k]

#print axioms splitPairs
theorem nn (P : Phys → Phys → Prop) : 0 ≤ part i B R P := by
  unfold part
  apply sum_nonneg
  intro p _
  apply sum_nonneg
  intro q _
  split
  · exact keptPositive i B R p q
  · exact le_rfl

#print axioms nn
theorem cover :
    fourthEarlier i B R ≤ part i B R together + part i B R late + rest i B R := by
  unfold fourthEarlier rest
  split
  · rw [add_zero]
    exact add_nonneg (nn _ _ _ _) (nn _ _ _ _)
  exact (splitPairs i B R).le

#print axioms cover
theorem amountCover :
    amount i (fourthEarlier i) ≤
      amount i (fun b r => part i b r together) +
      amount i (fun b r => part i b r late) + amount i (rest i) := by
  unfold amount
  rw [←mul_add,←mul_add,←umean_add,←umean_add]
  apply mul_le_mul_of_nonneg_left _ (Cells.nonneg _ _)
  apply umean_mono
  intro b
  rw [←umean_add,←umean_add]
  exact umean_mono fun r => cover i b r

#print axioms exclusive
#print axioms amountCover
end
end Short2755.Primary.TrioCross.Extensions
