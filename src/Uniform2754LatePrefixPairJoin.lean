import Uniform2754LatePrefixSurvive
import Uniform2754LatePrefixModes

/-! On a pending date only the inner helper can join. Its join and
the presence of service are exactly the two predicates on the mode. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
open PairPrice
variable {y : Fin n → Ticket} {tr : Trace n j} {p : Bool → Fin n} {u : Fin j}

theorem centered_lift {s v : Site} {d : ℤ} (small : d.natAbs ≤ 4) (site : shifted s v d) :
    v = s ↔ d = 0 := by
  unfold shifted Geometry.same at site
  rw [Fin.ext_iff]
  omega

def pendingMode (x : Ticket) (y : Fin n → Ticket) (p : Bool → Fin n) (t : ℕ) :=
  let a := Event.turn x t
  pairMode a (Event.turn x (t+1)) (Event.turn (y (p a)) (t+1))

theorem pending_info (h : Legal k x y tr) (e : tr u = some (.inr p)) :
    let a := Event.turn x u.val
    let t := u.val+1
    (central k x y (p a) (t+1) ↔ pendingMode x y p u.val = 2) ∧
    ¬central k x y (p (!a)) (t+1) ∧
    (free x tr t ↔ pendingMode x y p u.val = 0) := by
  let a := Event.turn x u.val
  let t := u.val+1
  have use := (h.double u p e).2
  have eq (z : Bool) : shifted ((Event.path k x).site (t+1))
      ((Event.path k (y (p z))).site (t+1))
      (PairPrice.delta a z (Event.turn (y (p z)) t) (Event.turn x t)) :=
    pendingChild _ _ _ _ (use z).1 (use z).2
  obtain ⟨small,_,large,bound⟩ := offsets a (Event.turn x t)
    (Event.turn (y (p a)) t) (Event.turn (y (p (!a))) t)
  refine ⟨(centered_lift (by omega) (eq a)).trans (pending_join _ _ _).symm,?_,?_⟩
  · intro hit
    have zero := (centered_lift bound (eq (!a))).mp hit
    rw [zero] at large
    omega
  · dsimp only [free,pendingMode]
    rw [pending_service,Nat.add_sub_cancel]
    exact ⟨And.right,fun hit => ⟨⟨_,u,p,a,rfl,e,rfl⟩,hit⟩⟩

theorem pending_joins (h : Legal k x y tr) (e : tr u = some (.inr p)) :
    joins k x y (u.val+1) (waiting tr (u.val+1)) =
      if pendingMode x y p u.val = 2 then {p (Event.turn x u.val)} else ∅ := by
  have now : atTime tr u.val = some (.inr p) := by simpa [atTime,u.isLt] using e
  rw [(uses_pair now).2]
  let a := Event.turn x u.val
  obtain ⟨inner,outer,_⟩ := pending_info h e
  ext i
  rw [joins,mem_filter,mem_image]
  split
  · rename_i mode
    rw [mem_singleton]
    constructor
    · rintro ⟨⟨z,_,rfl⟩,onSite⟩
      have casesZ : z = a ∨ z = !a := by cases z <;> cases a <;> decide
      rcases casesZ with rfl|rfl
      · rfl
      · exact (outer onSite).elim
    · rintro rfl
      exact ⟨⟨a,mem_univ _,rfl⟩,inner.mpr mode⟩
  · rename_i mode
    simp only [notMem_empty,iff_false]
    rintro ⟨⟨z,_,rfl⟩,onSite⟩
    have casesZ : z = a ∨ z = !a := by cases z <;> cases a <;> decide
    rcases casesZ with rfl|rfl
    · exact mode (inner.mp onSite)
    · exact outer onSite

#print axioms pending_joins
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
