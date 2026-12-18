import Uniform2754ChainRepairTable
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
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
variable {q z : ℕ} {E : ℕ → ℕ → ℚ} {C : ℕ → ℚ}
def normal (q z n B : ℕ) (C : ℕ → ℚ) (E : ℕ → ℕ → ℚ) :=
  ∀ U : Finset (Fin n),∀ R : Finset (Roles n),(∀ p∈R,p.support=U) →
    (∑ p∈R,avg (ordinaryCharge q z B E p) * p.fee q z B) ≤ C U.card * U.card.factorial

theorem normalCeiling (l : B=28 ∨ B=32) (m : correct n E)
    (u : normal q z n B C E) : Plan.repairedCeiling q z n k B C := by
  apply scalarCeiling l m
  intro U R h
  refine le_trans ?_ (u U R h)
  rw [div_le_iff₀ (by positivity),sum_mul]
  refine sum_le_sum fun p _ => ?_
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (p.nonneg _ _ _)
  refine le_trans (avgMono (ordinaryCap m p)) ?_
  rw [avg,avg,←mul_sum]
  exact le_of_eq (by ring)
#print axioms normalCeiling
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

