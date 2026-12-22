import Uniform2754CompleteTargetCopies
import Uniform2754CompleteLaneDensity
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


def baseRate (l : ℕ) (S : Fin n → Finset Seed) (i : Fin n) : ℚ :=
  (S i).card / (2 : ℚ)^46 / 2^l

/-- The input records the last appointment of each helper. After this
appointment its future bits must be unrestricted. -/
theorem cylinderRenew {b : ℕ} (hb : b ≤ s) (hs : s ≤ 36) (hB : B ≤ s)
    (prog : ∀ i, program s (c i) (g i))
    (T K A M : Finset (Fin n)) (sub : T ⊆ A)
    (idle : ∀ i, i ∉ A → ∀ a ∈ g i, a = .idle)
    (v : DrawRanks n) (t : Tape) (U : Finset Tape)
    (front : ∀ r ∈ U, ∀ i < b, bitAt r i = bitAt t i)
    (site : ∀ r ∈ U, (goal B r).site b = (goal B t).site b)
    (tail : ∀ r ∈ U, ∀ i : Fin (46-s), r ⟨i.val,by omega⟩ = t ⟨i.val,by omega⟩)
    (S : Fin n → Finset Seed) (last : Fin n → ℕ)
    (early : ∀ i, last i ≤ s) (plain : ∀ i ∉ M, last i = b)
    (closed : ∀ i ∈ A, TailClosed ((early i).trans (by omega : s ≤ 46)) (S i)) :
    let l := min (s-b) 11
    let level := fun i => l-(s-last i)
    (∑ r ∈ U, renewCount B (Account.restrict (goal B r) s S g) T K v r) ≤
      (ceiling (2^(s-b)) : ℚ) * (2049 * ((∏ i ∈ A, baseRate l S i) * markedFactor M A level) *
        renewCount B (Account.restrict (goal B t) s (expand S A) g) T K v t) := by
  let l := min (s-b) 11
  let level := fun i => l-(s-last i)
  have bound (i) (hi : i ∈ A) := laneDensity (early i) (by omega : s ≤ 46)
    (closed i hi) (min_le_right (s-b) 11)
  refine residueRenew hs hB prog T K A M sub idle v t U tail _
    (targetCopies hb (by omega) t U front site tail) S level (baseRate l S)
    (fun i => by unfold baseRate; positivity) (fun i hi => (bound i hi).1) ?_
  intro i hi
  have eq : surcharge M level i = 2^(level i) := by
    by_cases hm : i ∈ M
    · rw [surcharge,if_pos hm]
      change 1 + ((2 : ℚ)^(level i) - 1) = _
      ring
    have z : level i = 0 := by unfold level l; rw [plain i hm];omega
    simp [surcharge,hm,z]
  rw [eq]
  exact (bound i hi).2

#print axioms cylinderRenew
end Coins.Density
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
