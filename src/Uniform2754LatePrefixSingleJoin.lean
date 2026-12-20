import Uniform2754LatePrefixSizes

/-! The only direct action that increases the center count is a
centered send. An idle or pair date has no new direct observation. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ}

def joined (d : Check) : ℕ := if d = .join then 1 else 0

theorem direct_joins (h : Legal k x y tr) (t : ℕ) :
    (joins k x y t (singles tr t)).card = joined (decision k x y tr t) := by
  unfold decision
  cases e : atTime tr t with
  | none =>
    have nil : singles tr t = ∅ := by ext i; simp [singles_iff,e]
    simp only [nil,joins,filter_empty,card_empty]
    split <;> rfl
  | some a =>
    cases a with
    | inr p =>
      have nil : singles tr t = ∅ := by ext i; simp [singles_iff,e]
      simp [nil,joins,joined]
    | inl q =>
      obtain ⟨i,z⟩ := q
      have one : singles tr t = {i} := by ext a; simp [singles_iff,e,eq_comm]
      have eq : joins k x y t (singles tr t) =
          if central k x y i (t+1) then {i} else ∅ := by
        ext a
        rw [one,joins,mem_filter,mem_singleton]
        split <;> simp only [mem_singleton,notMem_empty] <;> grind
      rw [eq]
      cases z
      · by_cases center : central k x y i (t+1) <;> simp [center,joined]
      · have off : ¬central k x y i (t+1) := by
          have lt : t < j := by by_contra no; simp [atTime,no] at e
          have obs := (h.single ⟨t,lt⟩ i true (by simpa [atTime,lt] using e)).2.2
          intro c
          have bad : (Event.path k x).site (t+1) = Sibling (Event.path k x) t := c.symm.trans obs
          rw [Path.follows] at bad
          exact stepDiff _ _ bad
        simp [off,joined]

#print axioms direct_joins
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
