import Uniform2754LatePrefixTail

/-! An injected family of discounts. Store the final observation date
of each discounted lane. The permanence lemma makes this independent
of every future choice. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {y : Fin n → Ticket} {tr : Trace n j} {s : State} {t : ℕ} {D : Finset (Fin n)}
variable {i : Fin n}

def discountBlock (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (i : Fin n) :=
  (observed k x y tr (j+1) i - 1) / 4

structure Discounts (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j)
    (t : ℕ) (D : Finset (Fin n)) : Prop where
  dates : ∀ i ∈ D, ∃ u < t, j ≤ u+8 ∧ i ∈ touched k x y tr u ∧
    2 ≤ (gap k x (y i) (u+1)).natAbs ∧ observed k x y tr (j+1) i = u+1 ∧
    i ∉ active k x y tr (j+1)
  distinct : Set.InjOn (discountBlock k x y tr) ↑D

theorem Discounts.none (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) :
    Discounts k x y tr 0 ∅ := by constructor <;> simp

theorem Discounts.skip (d : Discounts k x y tr t D) : Discounts k x y tr (t+1) D := by
  refine ⟨?_,d.distinct⟩
  intro i mem
  obtain ⟨u,lt,w⟩ := d.dates i mem
  exact ⟨u,by omega,w⟩

theorem Discounts.add (d : Discounts k x y tr t D) (h : Legal k x y tr)
    (st : Recorded k x y tr t s) (le : t ≤ j) (disc : rebate (rowFor k n j) t s = true)
    (hit : i ∈ touched k x y tr t) (big : 2 ≤ (gap k x (y i) (t+1)).natAbs) :
    Discounts k x y tr (t+1) (insert i D) := by
  have late : j ≤ t+8 := (rebate_spec _ _ _).mp disc |>.1
  obtain ⟨eq,off⟩ := late_observation h le late hit big
  have sep (v : Fin n) (hv : v ∈ D) :
      discountBlock k x y tr v ≠ discountBlock k x y tr i := by
    obtain ⟨u,lt,old,mem,b,e,_⟩ := d.dates v hv
    rw [discountBlock,discountBlock,e,eq,Nat.add_sub_cancel,Nat.add_sub_cancel]
    exact Signals.disjoint st le disc lt old ⟨v,mem,b⟩
  constructor
  · intro v hv
    rcases mem_insert.mp hv with rfl|m
    · exact ⟨t,by omega,late,hit,big,eq,off⟩
    · exact d.skip.dates v m
  · intro v hv w hw e
    rcases mem_insert.mp hv with rfl|mv <;> rcases mem_insert.mp hw with rfl|mw
    · rfl
    · exact (sep _ mw e.symm).elim
    · exact (sep _ mv e).elim
    · exact d.distinct mv mw e

theorem Discounts.current (d : Discounts k x y tr t D) (le : t ≤ j+1) (mem : i ∈ D) :
    observed k x y tr t i = observed k x y tr (j+1) i ∧
    j < observed k x y tr t i + 8 := by
  obtain ⟨u,lt,late,hit,_,eq,_⟩ := d.dates i mem
  have ub : observed k x y tr t i ≤ observed k x y tr (j+1) i := lastObs_mono _ _ le
  have lb : u+1 ≤ observed k x y tr t i := (lastObs_bound _ _ _).2.2 _ lt (mem_touched.mp hit)
  omega

#print axioms Discounts.add
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
