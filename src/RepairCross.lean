import TracePool
namespace Short2755.Primary.FullGuard
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

open Trio (Phys dest directNN number)
open TrioCross (amount lost)
open Shared
variable (i : Fin 31) (B : Fin (load i) → Rank.Path) (R : Matrix (load i))
def repairSelf (f g : Phys → ℚ) :=
  (∑ p, ((f p)^2 - (g p)^2) * second (occupancy i B (dest i p))) / (4*d .equal)

def away (sameDest : Bool) (t : Phys → ℚ) :=
  (∑ p, ∑ q ∈ univ.erase p,
    if decide (dest i p = dest i q) = sameDest then
      delta i B R p * t q * GG i B (dest i p) (dest i q) else 0) / (4*d .equal)

def repairCross :=
  away i B R true (delta i B R) + away i B R true (fun q => 2 * trimmed i B R q) +
  (away i B R false (delta i B R) + away i B R false (fun q => 2 * trimmed i B R q))

theorem selfBound (p : Phys) :
    delta i B R p * plus i B R p * GG i B (dest i p) (dest i p) ≤
    ((Trio.full i B R p)^2 - (Trio.direct i B R p)^2) * second (occupancy i B (dest i p)) := by
  rw [GG,if_pos rfl]
  simp only [second,pow_two]
  apply mul_le_mul_of_nonneg_right _ (umean_nonneg fun _ => mul_self_nonneg _)
  have h := mul_le_mul_of_nonneg_left (trimLE i B R p) (sub_nonneg.mpr (Trio.direct_le i B R p))
  unfold plus delta
  nlinarith only [h]

theorem repairSplit :
    cheaper i B R ≤ repairCross i B R +
    repairSelf i B (Trio.full i B R) (TrioRepair.allowed i B R) +
    repairSelf i B (TrioRepair.allowed i B R) (Trio.direct i B R) := by
  apply (min_le_right _ _).trans
  have hd := (repricing .equal).1
  unfold square repairCross away repairSelf
  simp only [←add_div,←sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro p _
  rw [←sum_erase_add _ _ (mem_univ p),add_assoc,←add_mul,sub_add_sub_cancel]
  apply add_le_add _ (selfBound i B R p)
  apply le_of_eq
  apply sum_congr rfl
  intro q _
  by_cases e : dest i p = dest i q <;> simp [e,plus] <;> ring

#print axioms repairSplit
end
end Short2755.Primary.FullGuard
