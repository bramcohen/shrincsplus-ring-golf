import Uniform2754CarrierRankMove

/-! Identify the two participant counts and the survivor count in
the checked run sum with the fields of an available block. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
namespace Coins.Account.CarrierFinite
open Colors PhysicalRanks Wide.Repair.Hybrid CarrierSupply
variable {n : ℕ}
set_option maxHeartbeats 1800000

theorem view_bits (r : Run) (vs : List Visit) (p : Lane) (last : Bool) :
    ((r.atSlot 0).central=true ↔ (view r vs).advances last p = .centered) ∧
    (view r vs).starts = (r.atSlot 0).central ∧
    (view r vs).finishes = (r.atSlot 3).live := by
  by_cases h : r = .dark
  · subst r
    cases vs with
    | nil => cases p <;> cases last <;> decide
    | cons u vs => by_cases e : u.now <;> simp [view,e,Operation.advances,
        Operation.starts,Operation.finishes,Run.atSlot,Reentry.Event.central,Reentry.Event.live]
  simp only [view,h,if_false]
  split_ifs <;> simp_all [Operation.advances,Operation.starts,Operation.finishes]

theorem run_counts (R : Fin n → Run) (vs : Fin n → List Visit) (p : Lanes n) (last : Bool) :
    let o := fun i => view (R i) (vs i)
    let K := find (fun i => (o i).advances last (p i)) .centered
    first R = K ∧ K.card = (∑ i, takeBit ((o i).starts=true)) ∧
    (final R).card = ∑ i, takeBit ((o i).finishes=true) := by
  intro o K
  have e : first R = K := by
    ext i
    simp only [first,K,find,mem_filter,mem_univ,true_and]
    exact (view_bits (R i) (vs i) (p i) last).1
  refine ⟨e,?_,?_⟩
  · rw [← e,first,card_filter]
    refine sum_congr rfl fun i _ => ?_
    simp only [o,(view_bits (R i) (vs i) (p i) last).2.1,takeBit]
  · rw [final,card_filter]
    refine sum_congr rfl fun i _ => ?_
    simp only [o,(view_bits (R i) (vs i) (p i) last).2.2,takeBit]

theorem available_runs {g q f d : ℕ} {M : Policies} {z : Lanes n} {b : Bin n}
    (ok : b.available g q f d M z) :
    b.Y.run ∈ traces (participants b.Y.run) ∧ first b.Y.run = find z .centered ∧
    (find z .centered).card = (binBlock g d b).k ∧
    (final b.Y.run).card = (binBlock g d b).survivors := by
  obtain ⟨u,rfl,hu,rfl⟩ := ok
  exact ⟨hu.1,run_counts u.run (u.visits g d) u.next (decide (d=32))⟩

#print axioms available_runs
end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
