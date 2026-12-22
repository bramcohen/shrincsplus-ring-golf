import Uniform2754CompleteTrial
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

def test (s B : ℕ) (g : Fin n → List Act) (T K : Finset (Fin n)) (v : DrawRanks n)
    (t : Tape) (u : Bonus n) (x : Fin n → Seed) :=
  if ∀ i, Account.reads (play (x i)) (goal B t) s (g i) then
    Masks.ind (terminalTrial B T K v t u.1 x u.2)
  else 0

theorem renewEq (s B : ℕ) (g : Fin n → List Act) (S : Fin n → Finset Seed)
    (T K : Finset (Fin n)) (v : DrawRanks n) (t : Tape) :
    renewCount B (Account.restrict (goal B t) s S g) T K v t =
      avg (fun u => ∑ x ∈ Fintype.piFinset S, test s B g T K v t u x) := by
  have eq : Fintype.piFinset (Account.restrict (goal B t) s S g) =
      (Fintype.piFinset S).filter (fun x => ∀ i, Account.reads (play (x i)) (goal B t) s (g i)) := by
    ext x
    simp only [Fintype.mem_piFinset,Account.restrict,mem_filter,forall_and]
  unfold renewCount test
  simp only [eq,sum_filter]

theorem renewBound (hs : s ≤ 36) (prog : ∀ i, program s (c i) (g i))
    (S : Fin n → Finset Seed) (A : Finset (Fin n)) (d : Fin n → ℚ)
    (bound : ∀ i ∈ A, bounded s (S i) (d i))
    (T K : Finset (Fin n)) (v : DrawRanks n) (t : Tape) :
    renewCount B (Account.restrict (goal B t) s S g) T K v t ≤
      (∏ i ∈ A, d i) * renewCount B (Account.restrict (goal B t) s (expand S A) g) T K v t := by
  rw [renewEq,renewEq,←Return.avgMultiple]
  apply avgMono
  intro u
  refine enlarge (by omega : s ≤ 46) S A d bound _ ?_ ?_
  · intro x
    unfold test Masks.ind
    split_ifs <;> norm_num
  intro x y h
  have e : (∀ i, Account.reads (play (x i)) (goal B t) s (g i)) ↔
      ∀ i, Account.reads (play (y i)) (goal B t) s (g i) :=
    forall_congr' fun i => (agree hs (congrFun h i)).reads le_rfl (prog i)
  simp only [test,e,trialAfter hs h t u]

#print axioms renewBound
end Coins.Density
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
