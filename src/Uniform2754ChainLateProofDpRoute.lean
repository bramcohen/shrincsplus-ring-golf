import Uniform2754ChainLateProofTraceServe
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

inductive Action (n : ℕ) where
  | idle
  | single (i : Fin n) (center hit : Bool)
  | duo (q : Bool → Fin n)

def takes (k : Fin 3) (x : Ticket) (y : Bucket n) (a : Schedule n j) (d : Fin j) :
    Action n → Prop
  | .idle => fresh k x y a d.val = ∅ ∧ ¬∃ q, a d = .inr q
  | .single i center hit => fresh k x y a d.val = {i} ∧ a d = .inl (i,hit) ∧
      (center = true ↔ together k x (y i) d.val)
  | .duo q => fresh k x y a d.val = ∅ ∧ a d = .inr q

theorem takes_some (plan : admissibleStops k x y a r) (d : Fin j) :
    ∃ act, takes k x y a d act := by
  by_cases empty : fresh k x y a d.val = ∅
  · by_cases pair : ∃ q, a d = .inr q
    · obtain ⟨q,h⟩ := pair
      exact ⟨.duo q,empty,h⟩
    · exact ⟨.idle,empty,pair⟩
  obtain ⟨i,m⟩ := nonempty_iff_ne_empty.mpr empty
  obtain ⟨e,s,hit,h⟩ := fresh_direct plan m
  have eq := Fin.ext s
  subst e
  refine ⟨.single i (decide (together k x (y i) d.val)) hit,?_,h,by simp⟩
  ext l
  rw [mem_singleton]
  exact ⟨fun hl => card_le_one.mp (fresh_count plan d.val) l hl i m,fun e => e.symm ▸ m⟩

theorem idle_reason (plan : admissibleStops k x y a r) (d : Fin j)
    (idle : takes k x y a d .idle) : grant k x a d.val ∨ (retained k x y a d.val).card ≠ 0 := by
  cases eq : a d with
  | inr q => exact (idle.2 ⟨q,eq⟩).elim
  | inl s =>
    obtain ⟨i,hit⟩ := s
    by_cases m : i ∈ retained k x y a d.val
    · exact .inr (card_pos.mpr ⟨i,m⟩).ne'
    left
    apply servedPending plan eq
    by_contra off
    have mem : i ∈ fresh k x y a d.val := mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,.single d hit eq,m⟩,off⟩
    rw [idle.1] at mem
    exact notMem_empty _ mem

#print axioms takes_some
#print axioms idle_reason
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
