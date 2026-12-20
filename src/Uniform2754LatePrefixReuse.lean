import Uniform2754LatePrefixUses
import Uniform2754LatePrefixSites
import Uniform2754LatePrefixDormant

/-! A direct reactivation reaches its goal at the current date,
whereas a pair reaches it one date later. In both cases the old
release precedes the current block. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {y : Fin n → Ticket} {tr : Trace n j} {i : Fin n} {t r fee : ℕ}
variable {H : Ticket → Prop}

theorem Legal.single_age (h : Legal k x y tr) (mem : i ∈ singles tr t)
    (old : Dormant k x j H r fee) (hy : H (y i)) (le : r ≤ t) (pos : 0 < r) :
    r+8 ≤ t := by
  obtain ⟨u,z,rfl,e⟩ := (mem_filter.mp mem).2
  obtain ⟨far,site,_⟩ := serves_pin _ _ _ _ (h.single u i z e).2.2
  cases far
  · exact old.age (g:=.center) le (direct_distance (Event.path k x) u.val false)
      (y:=y i) ⟨hy,site⟩ pos
  · exact old.age (g:=.alternate) le (direct_distance (Event.path k x) u.val true)
      (y:=y i) ⟨hy,site⟩ pos

theorem Legal.pair_age (h : Legal k x y tr) (mem : i ∈ waiting tr (t+1))
    (old : Dormant k x j H r fee) (hy : H (y i)) (le : r ≤ t) (pos : 0 < r) :
    r+8 ≤ t+1 := by
  obtain ⟨u,p,z,e,choice,rfl⟩ := (mem_filter.mp mem).2
  obtain ⟨off,use⟩ := (h.double u p choice).2 z
  have far := pairDistance (Event.path k x) u.val z off use
  rw [e] at far
  split at far
  · exact old.age (g:=.alternate) (Nat.le_succ_of_le le) far (y:=_) ⟨hy,rfl⟩ pos
  · exact old.age (g:=.outer) (Nat.le_succ_of_le le) far (y:=_) ⟨hy,rfl⟩ pos

theorem Legal.reuse (h : Legal k x y tr) (mem : i ∈ newUses tr t)
    (old : Dormant k x j H r fee) (hy : H (y i)) (le : r ≤ t) (pos : 0 < r) :
    r+8 ≤ j ∧ r ≤ t/4*4 := by
  rcases mem_union.mp mem with single|pair
  · have age := h.single_age single old hy le pos
    obtain ⟨u,z,e,_⟩ := (mem_filter.mp single).2
    omega
  · have age := h.pair_age pair old hy le pos
    obtain ⟨u,p,z,e,_⟩ := (mem_filter.mp pair).2
    omega

#print axioms Legal.reuse
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
