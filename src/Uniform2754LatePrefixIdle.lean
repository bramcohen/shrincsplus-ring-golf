import Uniform2754LatePrefixCalendar
import Uniform2754LatePrefixParents

/-! Idle dates with no divergence and no free pending service must
be served by a passing rank among the already active lanes. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset RankMask
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

namespace Prefix
variable {y : Fin n → Ticket} {a : Fin j → Action n} {L : Fin n → ℕ → Prop}

/-- Only these positive observations are needed for the earlier tests.
The negative direct test on a pair date need not replay on the entire bucket. -/
structure Observations (k : Fin 3) (x : Ticket) (y : Fin n → Ticket)
    (a : Fin j → Action n) : Prop where
  visit : ∀ t i, a t = .inl (i,true) →
    (Event.path k (y i)).site (t.val+1) = Sibling (Event.path k x) t.val
  send : ∀ t i, a t = .inl (i,false) →
    Sibling (Event.path k (y i)) t.val = Sibling (Event.path k x) t.val ∧
    Event.digits x t.val ≤ Event.digits (y i) t.val
  parents : ∀ t p, a t = .inr p → ∀ z,
    (Event.path k (y (p z))).site (t.val+1) ≠ Sibling (Event.path k x) t.val ∧
    Pair ((Event.path k (y (p z))).site (t.val+1)) (Alias29.step (Sibling (Event.path k x) t.val) z)

theorem Observations.direct (obs : Observations k x y a) (t : Fin j)
    (i : Fin n) (u : Bool) (e : a t = .inl (i,u)) :
    Pair ((Event.path k (y i)).site t.val) (Sibling (Event.path k x) t.val) := by
  cases u
  · rw [←(obs.send t i e).1]
    exact pairStep _ _
  · rw [←obs.visit t i e, Path.follows]
    exact pairStep _ _

theorem Observations.pending_free (obs : Observations k x y a) {i : Fin n} {t : ℕ}
    (h : pending (some ∘ a) i t)
    (serve : Pair ((Event.path k (y i)).site t) (Sibling (Event.path k x) t)) :
    free x (Prefix.erase a (central k x y) L) t := by
  refine ⟨⟨i,(pending_erase _ _ _ _ _).mpr h⟩,?_⟩
  obtain ⟨s,p,z,rfl,hp,rfl⟩ := h
  obtain ⟨off,parent⟩ := obs.parents s p (Option.some.inj hp) z
  rw [Nat.add_sub_cancel]
  by_contra ne
  have turn : (Event.path k x).dir (s.val+1) = !((Event.path k x).dir s.val) := by
    change Event.turn x (s.val+1) = !(Event.turn x s.val)
    revert ne
    cases Event.turn x (s.val+1) <;> cases Event.turn x s.val <;> decide
  exact pendingBlocked _ _ z off parent turn serve

theorem Observations.rank_ok (obs : Observations k x y a)
    (logs : ∀ i u, L i (u+1) ↔ logAt (some ∘ a) i (u+1))
    (last : ∀ i ∈ active k x y (Prefix.erase a (central k x y) L) j,
      Event.digits (y i) j < Event.digits x j) :
    (calendar k x y (Prefix.erase a (central k x y) L)).tests.ok
      (vectorOf x) (vectorOf ∘ y) := by
  apply calendar_ok _ _ _ _ _ _ last
  · intro t lt i h
    unfold sends atTime at h
    rw [dif_pos lt] at h
    exact (obs.send _ _ ((erase_single _ _ _ _ _ _).mp h).1).2
  · intro t lt none no stay
    let s : Fin j := ⟨t,lt⟩
    unfold atTime at none
    rw [dif_pos lt] at none
    change Prefix.erase a (central k x y) L s = Option.none at none
    cases e : a s with
    | inr p =>
      have hit := (erase_pair a (central k x y) L s p).mpr e
      rw [none] at hit
      contradiction
    | inl q =>
      obtain ⟨i,u⟩ := q
      have off : ¬pending (some ∘ a) i s.val :=
        fun h => no (obs.pending_free h (obs.direct s i u e))
      have was : live (central k x y i) (L i) s.val := by
        by_contra notLive
        have hit := (erase_single a (central k x y) L s i u).mpr ⟨e,notLive,off⟩
        rw [none] at hit
        contradiction
      have mem : i ∈ active k x y (Prefix.erase a (central k x y) L) t :=
        mem_filter.mpr ⟨mem_univ _,(erase_seen a _ L logs i t).mp was.1,was.2⟩
      refine ⟨i,mem,?_⟩
      cases u
      · exact (obs.send s i e).2
      · have eq : (Event.path k x).site (t+1) = Sibling (Event.path k x) t :=
          (stay i mem).symm.trans (obs.visit s i e)
        rw [Path.follows] at eq
        exact (stepDiff _ _ eq).elim

#print axioms Observations.rank_ok
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
