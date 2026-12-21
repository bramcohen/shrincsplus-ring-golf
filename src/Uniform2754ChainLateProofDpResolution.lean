import Uniform2754ChainLateProofDpRouteSets
import Uniform2754ChainLateProofPendingFee
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n}
variable {a : Schedule n j} {r : Fin n → ℕ}

structure Resolution (k : Fin 3) (x : Ticket) (y : Bucket n) (a : Schedule n j)
    (t : ℕ) (pend : Bool) (m : ℕ) (J : Finset (Fin n)) : Prop where
  serves : (pend && m = 0) = true ↔ grant k x a t
  joins : pending a t ∩ retained k x y a (t+1) = J
  size : J.card = if m = 2 then 1 else 0

theorem no_resolution {t : ℕ} (matchPair : pairMatches a t none) :
    Resolution k x y a t false 0 ∅ := by
  refine ⟨?_,?_,rfl⟩
  · refine iff_of_false (by decide) ?_
    rintro ⟨d,e,⟨q,p⟩,_⟩
    cases (matchPair q).mpr ⟨d,e,p⟩
  · rw [←pair_set_eq matchPair]
    simp [pairSet]

def pendingJoin (q : Bool → Fin n) (prev c v : Bool) : Finset (Fin n) :=
  if (outcome prev c v).val = 2 then {q prev} else ∅

theorem pair_resolution (plan : admissibleStops k x y a r) (d : Fin j)
    (q : Bool → Fin n) (pair : a d = .inr q) :
    let prev := Event.turn x d.val
    let c := Event.turn x (d.val+1)
    let v := Event.turn (y (q prev)) (d.val+1)
    Resolution k x y a (d.val+1) true (outcome prev c v).val (pendingJoin q prev c v) := by
  let prev := Event.turn x d.val
  let c := Event.turn x (d.val+1)
  let v := Event.turn (y (q prev)) (d.val+1)
  have serves : (outcome prev c v).val = 0 ↔ prev = c := by
    cases prev <;> cases c <;> cases v <;> decide
  have joins : (outcome prev c v).val = 2 ↔ c ≠ prev ∧ v = prev := by
    cases prev <;> cases c <;> cases v <;> decide
  refine ⟨?_,?_,?_⟩
  · simp only [Bool.true_and,decide_eq_true_eq]
    refine serves.trans ⟨fun h => ⟨d,rfl,⟨q,pair⟩,h⟩,?_⟩
    rintro ⟨e,eq,_,h⟩
    have same : e = d := Fin.ext (Nat.succ.inj eq)
    subst e
    exact h
  · have test := plan.1 d
    rw [pair,positiveAt] at test
    have mem (b : Bool) : q b ∈ retained k x y a (d.val+2) ↔
        b = prev ∧ (outcome prev c v).val = 2 := by
      have hit := (pairRestart plan d pair).2 b
      have reach := next_iff.mpr (mem_union.mpr (.inr hit.2) :
        q b ∈ retained k x y a (d.val+1) ∪ restart k x y a (d.val+1))
      rw [retained,mem_filter,and_iff_right (mem_univ _),and_iff_right reach,
        pendingJoins (test b).1 (test b).2,joins]
      by_cases h : b = prev
      · subst b; rfl
      · exact iff_of_false (fun e => h e.1) (fun e => h e.1)
    ext i
    rw [mem_inter,pending_mem,pendingJoin]
    constructor
    · rintro ⟨⟨e,eq,p,h,b,rfl⟩,m⟩
      have same : e = d := Fin.ext (Nat.succ.inj eq)
      subst e
      have ep := Sum.inr.inj (h.symm.trans pair)
      subst p
      obtain ⟨hb,yes⟩ := (mem b).mp m
      rw [if_pos yes,hb]
      exact mem_singleton_self _
    · split
      next yes =>
        intro hi
        rw [mem_singleton] at hi
        subst i
        exact ⟨⟨d,rfl,q,pair,prev,rfl⟩,(mem prev).mpr ⟨rfl,yes⟩⟩
      next => simp
  · unfold pendingJoin
    split <;> simp

#print axioms pair_resolution
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
