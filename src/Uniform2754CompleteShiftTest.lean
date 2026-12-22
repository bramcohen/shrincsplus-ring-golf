import Uniform2754CompleteMarkedAverage
import Uniform2754CompleteRelative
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

/-- Recenter a helper key at the reference target, filling unobserved
bits arbitrarily. This also defines the test at unreachable residues. -/
def rebase (s : ℕ) (y : Site) (x : Seed) : Seed :=
  restore ((key s x).1 - y, (key s x).2) (fun _ => false)

theorem shiftedTest (hs : s ≤ 36) (hB : B ≤ s) (prog : ∀ i, program s (c i) (g i))
    (T K A : Finset (Fin n)) (sub : T ⊆ A)
    (idle : ∀ i, i ∉ A → ∀ a ∈ g i, a = .idle)
    (v : DrawRanks n) (u : Bonus n) (t : Tape)
    (y : Site) (x z : Fin n → Seed) (e : keys s x = shifted A y (keys s z)) :
    test s B g T K v t u (rebase s y ∘ x) = test s B g T K v t u z := by
  refine testRelative hs hB prog T K A sub idle v u t t _ _ (fun _ => rfl) ?_
  intro i hi
  have eq := congrFun e i
  simp only [keys, Function.comp_apply, shifted, if_pos hi] at eq
  simp only [Function.comp_apply,rebase,keyRestore,eq,add_sub_cancel_left,and_self]

theorem rebaseTest (hs : s ≤ 36) (hB : B ≤ s) (prog : ∀ i, program s (c i) (g i))
    (T K A : Finset (Fin n)) (sub : T ⊆ A)
    (idle : ∀ i, i ∉ A → ∀ a ∈ g i, a = .idle)
    (v : DrawRanks n) (u : Bonus n) (t t' : Tape) (x : Fin n → Seed)
    (tail : ∀ i : Fin (46-s), t ⟨i.val,by omega⟩ = t' ⟨i.val,by omega⟩) :
    test s B g T K v t u x =
      test s B g T K v t' u (rebase s (displacement s B t t') ∘ x) := by
  refine testRelative hs hB prog T K A sub idle v u t t' _ _ tail ?_
  intro i _
  simp only [Function.comp_apply,rebase,keyRestore,displacement]
  exact ⟨by abel,trivial⟩

#print axioms shiftedTest
#print axioms rebaseTest
end Coins.Density
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
