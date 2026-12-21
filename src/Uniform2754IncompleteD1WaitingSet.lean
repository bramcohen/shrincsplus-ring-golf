import Uniform2754IncompleteD1ExposedRoot
import Uniform2754IncompleteD1FixedLane

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

variable {n j t : ℕ} {k : Fin 3} {H : Conditions n} {K : Finset (Fin n)}
variable {p : Option (WaitingPair n)} {i : Fin n}

def pairSet (p : Option (WaitingPair n)) : Finset (Fin n) :=
  match p with
  | none => ∅
  | some w => {w.inner,w.outer}

theorem waitingSet (x : Ticket) (tr : Trace n j) (t : ℕ) :
    pairSet (waitingAt x tr t) = waiting tr t := by
  cases t with
  | zero => exact (waiting_zero tr).symm
  | succ t =>
    ext i
    simp only [waiting,pending,waitingAt,atTime]
    by_cases ht : t < j
    · rw [dif_pos ht]
      have eq (u : Fin j) : u.val + 1 = t + 1 ↔ u = ⟨t,ht⟩ := by simp [Fin.ext_iff]
      simp only [eq]
      cases h : tr ⟨t,ht⟩ with
      | none => simp [pairSet,h]
      | some a =>
        cases a with
        | inl a => simp [pairSet,h]
        | inr l =>
          cases Event.turn x t <;>
            simp [pairSet,h,Bool.exists_bool,eq_comm,or_comm]
    rw [dif_neg ht]
    have ne (u : Fin j) : u.val ≠ t := by omega
    simp [ne,pairSet]

theorem offTurn (z : TurnCase n) (off : i ∉ K ∪ pairSet p) :
    z.lanes p H K t i = H i := by
  have left := fun h => off (mem_union.mpr (.inl h))
  cases p with
  | none => exact prescribe_off _ _ _ left
  | some w =>
    have right : i ∉ ({w.inner,w.outer} : Finset (Fin n)) :=
      fun h => off (mem_union.mpr (.inr h))
    unfold TurnCase.lanes
    dsimp only
    rw [pairTurns,prescribe_off _ _ _ right,thinLanes,prescribe_off _ _ _ left]

theorem fixedTurn (z : TurnCase n) (hi : t < 46) (ok : readyPair k t H K p)
    (mem : i ∈ K ∪ pairSet p) (h : FixedAt k t (H i)) :
    FixedAt k (t+1) (z.lanes p H K t i) := by
  have first (hi' : i ∈ K) : FixedAt k (t+1) (thinLanes H K z.kept t z.parent i) := by
    rw [thinLanes,prescribe_mem _ _ _ hi']
    exact h.turn hi _
  cases p with
  | none => exact first (by simpa [pairSet] using mem)
  | some w =>
    unfold TurnCase.lanes
    dsimp only
    rw [pairTurns]
    by_cases pair : i ∈ ({w.inner,w.outer} : Finset (Fin n))
    · have off : i ∉ K := by
        obtain ⟨_,_,_,a,b⟩ := ok w rfl
        simp only [mem_insert,mem_singleton] at pair
        rcases pair with rfl|rfl <;> assumption
      rw [prescribe_mem _ _ _ pair,thinLanes,prescribe_off _ _ _ off]
      exact h.turn hi _
    rw [prescribe_off _ _ _ pair]
    exact first ((mem_union.mp mem).resolve_right pair)

#print axioms fixedTurn
#print axioms waitingSet
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
