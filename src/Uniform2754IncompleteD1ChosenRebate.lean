import Uniform2754IncompleteD1TraceState
import Uniform2754IncompleteD1RebateSlots

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix

variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Fin n → Ticket} {tr : Trace n j}

def chosen (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j)
    (t : ℕ) (i : Fin n) :=
  t ≤ j ∧ rebate (rowFor k n j) t (pathState k x y tr t) = true ∧
    i ∈ touched k x y tr t ∧ 2 ≤ (gap k x (y i) (t+1)).natAbs

def paidSet (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j)
    (pick : ℕ → Option (Fin n)) :=
  univ.filter fun i => ∃ t, pick t = some i ∧ chosen k x y tr t i

theorem paidBound (h : Legal k x y tr) (pick : ℕ → Option (Fin n)) {s : State}
    (seen : Recorded k x y tr (j+1) s) :
    (paidSet k x y tr pick).card ≤ highCount s ∧
      ∀ i ∈ paidSet k x y tr pick, 0 < observed k x y tr (j+1) i ∧ j < observed k x y tr (j+1) i + 8 := by
  let d := observed k x y tr (j+1)
  have facts (i : Fin n) (hi : i ∈ paidSet k x y tr pick) :
      pick (d i - 1) = some i ∧ d i - 1 ∈
        discounts (rowFor k n j) (extraAt k x y tr) (pathState k x y tr) ∧ 0 < d i ∧ j < d i + 8 := by
    obtain ⟨t,eq,le,reb,hit,big⟩ := (mem_filter.mp hi).2
    have late : j ≤ t+8 := ((rebate_spec _ _ _).mp reb).1
    have date : d i = t+1 := (late_observation h le late hit big).1
    rw [date,Nat.add_sub_cancel]
    exact ⟨eq,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le le),⟨i,hit,big⟩,reb⟩,by omega,by omega⟩
  refine ⟨?_,fun i hi => (facts i hi).2.2⟩
  have cap := discountSlots (pathState k x y tr) (fun t _ => (pathFacts h t).2.2) seen
  refine le_trans (card_le_card_of_injOn (fun i => d i - 1) ?_ ?_) cap
  · exact fun i hi => (facts i hi).2.1
  · intro i hi b hb e
    exact Option.some.inj (((facts i hi).1.symm.trans (congrArg pick e)).trans (facts b hb).1)

#print axioms paidBound
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
