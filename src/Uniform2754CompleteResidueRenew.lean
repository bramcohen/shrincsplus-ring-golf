import Uniform2754CompleteResidueSum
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

theorem residueRenew (hs : s ≤ 36) (hB : B ≤ s) (prog : ∀ i, program s (c i) (g i))
    (T K A M : Finset (Fin n)) (sub : T ⊆ A)
    (idle : ∀ i, i ∉ A → ∀ a ∈ g i, a = .idle)
    (v : DrawRanks n) (t : Tape) (U : Finset Tape)
    (tail : ∀ r ∈ U, ∀ i : Fin (46-s), r ⟨i.val,by omega⟩ = t ⟨i.val,by omega⟩)
    (q : ℕ) (copies : ∀ y, (U.filter fun r => displacement s B r t = y).card ≤ q)
    (S : Fin n → Finset Seed) (level : Fin n → ℕ) (d : Fin n → ℚ) (dn : ∀ i, 0 ≤ d i)
    (mean : ∀ i ∈ A, meanBound s (S i) (d i))
    (peak : ∀ i ∈ A, bounded s (S i) (d i * surcharge M level i)) :
    (∑ r ∈ U, renewCount B (Account.restrict (goal B r) s S g) T K v r) ≤
      (q : ℚ) * (2049 * ((∏ i ∈ A, d i) * markedFactor M A level) *
        renewCount B (Account.restrict (goal B t) s (expand S A) g) T K v t) := by
  simp_rw [renewEq]
  rw [← Return.avgMultiple,← Return.avgMultiple]
  let F := fun r u => ∑ x ∈ Fintype.piFinset S, test s B g T K v r u x
  have swap : (∑ r ∈ U, avg (F r)) = avg (fun u => ∑ r ∈ U, F r u) := by
    unfold avg
    rw [← sum_div,sum_comm]
  rw [swap]
  exact avgMono fun u => residueSum hs hB prog T K A M sub idle v u t U tail q copies S
    level d dn mean peak

#print axioms residueRenew
end Coins.Density
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
