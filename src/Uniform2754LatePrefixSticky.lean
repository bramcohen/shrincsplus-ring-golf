import Uniform2754LatePrefixGap

/-! A late nonzero release cannot be superseded by a later observation.
The bound uses geometry of the full route, independently of the choice
of history events in the proof tree. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {y : Fin n → Ticket} {tr : Trace n j} {t r : ℕ} {i : Fin n}

theorem gap_site {v : Ticket} (nz : gap k x v r ≠ 0) :
    (gap k x v r).natAbs ≤ 4 ∧
    shifted ((Event.path k x).site r) ((Event.path k v).site r) (gap k x v r) := by
  unfold gap at *
  split at nz
  · rename_i h
    rw [dif_pos h]
    exact h.choose_spec
  · contradiction

theorem release_sticks (h : Legal k x y tr)
    (nz : gap k x (y i) r ≠ 0) (late : j < r+8)
    (obs : seen (central k x y i) (logAt tr i) r) (le : r ≤ j+1) :
    observed k x y tr (j+1) i = r := by
  obtain ⟨small,site⟩ := gap_site nz
  have blocked {u : ℕ} (a : r ≤ u) (b : u ≤ j) (g : GoalSite)
      (far : distanceAtLeast ((Event.path k x).site u) ((Event.path k (y i)).site u) g.distance) :
      False := by
    have := (returnFee nz small g (reaches a nz site far)).1
    omega
  have off : ¬ central k x y i r := fun e => nz ((centered_lift small site).mp e)
  apply finalDate_eq le obs
  intro u up seen
  refine last_seen (fun _ => off) ?_ up seen
  intro v log
  cases v with
  | zero => omega
  | succ v =>
    by_contra no
    rcases log with ⟨s,z,rfl,e⟩|⟨s,p,z,rfl,e,rfl⟩
    · obtain ⟨far,_,loc,_⟩ := service_gap h e
      have dist := direct_distance (Event.path k x) s.val far
      rw [←loc] at dist
      cases far
      · exact blocked (by omega : r ≤ s.val) s.isLt.le .center dist
      · exact blocked (by omega : r ≤ s.val) s.isLt.le .alternate dist
    · obtain ⟨absent,serve⟩ := (h.double s p e).2 z
      have dist := pairDistance (Event.path k x) s.val z absent serve
      split at dist
      · exact blocked (by omega : r ≤ s.val+1) s.isLt .alternate dist
      · exact blocked (by omega : r ≤ s.val+1) s.isLt .outer dist

theorem late_observation (h : Legal k x y tr) (le : t ≤ j) (late : j ≤ t+8)
    (hit : i ∈ touched k x y tr t) (big : 2 ≤ (gap k x (y i) (t+1)).natAbs) :
    observed k x y tr (j+1) i = t+1 ∧ i ∉ active k x y tr (j+1) := by
  have nz : gap k x (y i) (t+1) ≠ 0 := by omega
  have fin := release_sticks (i:=i) h nz (by omega) (mem_touched.mp hit) (by omega)
  refine ⟨fin,?_⟩
  intro ha
  have up : j+1 ≤ observed k x y tr (j+1) i :=
    (lastObs_bound _ _ _).2.2 _ le_rfl (mem_active.mp ha).1
  have eq : t = j := by omega
  subst t
  obtain ⟨small,site⟩ := gap_site nz
  exact nz ((centered_lift small site).mp (mem_active.mp ha).2)

#print axioms late_observation
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
