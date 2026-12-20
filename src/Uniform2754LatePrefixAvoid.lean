import Uniform2754LatePrefixObserve

/-! Previously busy lanes can move only a small distance at their
next exposure. They cannot supply a new pair on that date. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {i : Fin n}

theorem pending_small (h : Legal k x y tr) (hit : pending tr i t) :
    ¬central k x y i t ∧
    ∃ d : ℤ, shifted ((Event.path k x).site (t+1)) ((Event.path k (y i)).site (t+1)) d ∧
      d.natAbs ≤ 4 := by
  obtain ⟨u,p,z,rfl,choice,rfl⟩ := hit
  obtain ⟨off,serve⟩ := (h.double u p choice).2 z
  refine ⟨pendingDifferent _ _ _ off serve,_,pendingChild _ _ _ _ off serve,?_⟩
  have bd (c : Bool) : c.toNat ≤ 1 := by cases c <;> decide
  have := bd ((Event.path k x).dir u.val)
  have := bd ((Event.path k x).dir (u.val+1))
  have := bd ((Event.path k (y (p z))).dir (u.val+1))
  have := bd z
  omega

theorem pair_not_busy (h : Legal k x y tr) (u : Fin j) (p : Bool → Fin n)
    (choice : tr u = some (.inr p)) (z : Bool) :
    p z ∉ busy k x y tr u.val := by
  obtain ⟨stay,use⟩ := h.double u p choice
  obtain ⟨off,serve⟩ := use z
  have diff := pendingDifferent _ _ z off serve
  intro mem
  rcases mem_union.mp mem with act|wait
  · exact diff (stay _ act)
  · obtain ⟨d,site,small⟩ := (pending_small h (mem_filter.mp wait).2).2
    have nz : d ≠ 0 := by
      intro e
      apply diff
      apply Fin.ext
      unfold shifted Geometry.same at site
      omega
    have far := pairDistance (Event.path k x) u.val z off serve d site nz
    split at far <;> omega

theorem pair_injective (h : Legal k x y tr) (u : Fin j) (p : Bool → Fin n)
    (choice : tr u = some (.inr p)) : Function.Injective p := by
  have use := (h.double u p choice).2
  have ne : p false ≠ p true := by
    intro eq
    apply pairDistinct _ (use false).1 (use false).2 (use true).2
    rw [eq]
  intro a b e
  cases a <;> cases b
  · rfl
  · exact (ne e).elim
  · exact (ne e.symm).elim
  · rfl

theorem busy_disjoint (h : Legal k x y tr) (t : ℕ) :
    Disjoint (active k x y tr t) (waiting tr t) := by
  apply disjoint_left.mpr
  intro i hi hw
  exact (pending_small h (mem_filter.mp hw).2).1 (mem_active.mp hi).2

#print axioms pair_not_busy
#print axioms pair_injective
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
