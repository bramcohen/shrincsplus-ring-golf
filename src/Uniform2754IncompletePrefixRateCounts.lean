import Uniform2754IncompletePrefixRateStep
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

namespace Stem.Layout

structure RateCounts where
  one : ℕ
  two : ℕ
  four : ℕ
  eight : ℕ
  deriving DecidableEq

def RateCounts.vector (v : RateCounts) : FeeVector :=
  (pushFee 1)^[v.one] ((pushFee 2)^[v.two]
    ((pushFee 4)^[v.four] ((pushFee 8)^[v.eight] emptyFees)))

def counts (s : Finset (Fin q)) (r : Fin q → ℚ) : RateCounts :=
  ⟨(s.filter fun a => r a = 1).card,(s.filter fun a => r a = 2).card,
    (s.filter fun a => r a = 4).card,(s.filter fun a => r a = 8).card⟩

theorem moveFee (r s : ℚ) (n : ℕ) (f : FeeVector) :
    (pushFee r)^[n] (pushFee s f) = pushFee s ((pushFee r)^[n] f) :=
  (feeCommute r s).iterate_left n f

theorem countsStep (r : Fin q → ℚ) {s : Finset (Fin q)} {a : Fin q}
    (ha : a ∉ s) (tier : r a = 1 ∨ r a = 2 ∨ r a = 4 ∨ r a = 8) :
    (counts (insert a s) r).vector = pushFee (r a) (counts s r).vector := by
  have fresh (v : ℚ) : a ∉ s.filter (fun i => r i = v) :=
    fun h => ha (mem_filter.mp h).1
  rcases tier with h|h|h|h <;>
    norm_num [counts,RateCounts.vector,filter_insert,h,fresh,Function.iterate_succ_apply',moveFee]

theorem vectorEq (r : Fin q → ℚ) (tier : ∀ a, r a = 1 ∨ r a = 2 ∨ r a = 4 ∨ r a = 8)
    (s : Finset (Fin q)) : orderedCost s r = (counts s r).vector := by
  induction s using Finset.induction_on with
  | empty => rw [orderedNil]; simp [counts,RateCounts.vector]
  | @insert a s ha ih => rw [orderedStep r ha,ih,countsStep r ha (tier a)]

#print axioms vectorEq
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
