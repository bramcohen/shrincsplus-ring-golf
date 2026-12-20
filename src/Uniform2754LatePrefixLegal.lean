import Uniform2754LatePrefixIdle

/-! Route conditions on an erased trace. All digit inequalities have
already been accounted for in the rank calendar. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {y : Fin n → Ticket} {tr : Trace n j}
variable {a : Fin j → Action n} {L : Fin n → ℕ → Prop}

def serves (w v : Path) (t : ℕ) (visit : Bool) :=
  (if visit then v.site (t+1) else Sibling v t) = Sibling w t

structure Legal (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) : Prop where
  single : ∀ t i z, tr t = some (.inl (i,z)) →
    i ∉ active k x y tr t.val ∧ ¬ pending tr i t.val ∧
    serves (Event.path k x) (Event.path k (y i)) t.val z
  double : ∀ t p, tr t = some (.inr p) → stays k x y tr t.val ∧ ∀ z,
    (Event.path k (y (p z))).site (t.val+1) ≠ Sibling (Event.path k x) t.val ∧
    Pair ((Event.path k (y (p z))).site (t.val+1)) (Alias29.step (Sibling (Event.path k x) t.val) z)
  idle : ∀ t, tr t = none → ¬free x tr t.val → (active k x y tr t.val).Nonempty
  last : stays k x y tr j

theorem Observations.legal (obs : Observations k x y a)
    (logs : ∀ i u, L i (u+1) ↔ logAt (some ∘ a) i (u+1))
    (eq : Prefix.erase a (central k x y) L = tr)
    (pairs : ∀ t p, a t = .inr p → stays k x y tr t.val)
    (last : stays k x y tr j) : Legal k x y tr := by
  subst tr
  refine ⟨?_,?_,?_,last⟩
  · intro t i z e
    obtain ⟨used,off,no⟩ := (erase_single _ _ _ _ _ _).mp e
    refine ⟨?_,fun h => no ((pending_erase _ _ _ _ _).mp h),?_⟩
    · intro h
      obtain ⟨h,c⟩ := (mem_filter.mp h).2
      exact off ⟨(erase_seen _ _ _ logs i t.val).mpr h,c⟩
    · cases z
      · exact (obs.send t i used).1
      · exact obs.visit t i used
  · intro t p h
    have used := (erase_pair _ _ _ _ _).mp h
    exact ⟨pairs t p used,obs.parents t p used⟩
  · intro t e no
    cases h : a t with
    | inr p =>
      have hit := (erase_pair a (central k x y) L t p).mpr h
      rw [e] at hit
      contradiction
    | inl q =>
      obtain ⟨i,z⟩ := q
      have np : ¬ pending (some ∘ a) i t.val :=
        fun p => no (obs.pending_free p (obs.direct t i z h))
      have was : live (central k x y i) (L i) t.val := by
        by_contra off
        have hit := (erase_single a (central k x y) L t i z).mpr ⟨h,off,np⟩
        rw [e] at hit
        contradiction
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,(erase_seen _ _ _ logs i t.val).mp was.1,was.2⟩⟩

#print axioms Observations.legal
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
