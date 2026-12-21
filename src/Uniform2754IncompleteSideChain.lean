import Uniform2754IncompleteSideFrame
namespace Uniform2754.SideEval.Wide
variable (cost : Nat → Nat → Nat) (fits : Nat → Nat → Bool) (scale stride gap stop : Nat)

def atRow (r : Nat) := sweep cost fits scale stride gap stop emptyFrame (stop-r)

theorem nextRow (r : Nat) (h : r < stop) :
    atRow cost fits scale stride gap stop r =
      advance cost fits scale stride gap r (atRow cost fits scale stride gap stop (r+1)) := by
  unfold atRow
  rw [show stop-r = stop-(r+1)+1 by omega,sweep,
    show stop-(stop-(r+1)+1) = r by omega]

theorem sweepRel {s : Frame} {hi : Nat} (small : hi ≤ stop)
    (h : Related (hi+gap) s (atRow cost fits scale stride gap stop hi))
    (k : Nat) (hk : k ≤ hi) :
    Related (hi-k+gap) (sweep cost fits scale stride gap hi s k)
      (atRow cost fits scale stride gap stop (hi-k)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [sweep,nextRow _ _ _ _ _ _ _ (by omega)]
    apply advanceRel
    rw [show hi-(k+1)+1 = hi-k by omega]
    exact ih (by omega)

theorem chainRel {hi : Nat} {s result : Frame}
    (hc : Chain (segment cost fits scale stride gap) hi s result) (small : hi ≤ stop)
    (h : Related (hi+gap) s (atRow cost fits scale stride gap stop hi)) :
    Related gap result (atRow cost fits scale stride gap stop 0) := by
  induction hc with
  | done => simpa using h
  | @step lo hi s s' z le eq _ ih =>
    apply ih (by omega)
    have rel := sweepRel cost fits scale stride gap stop small h (hi-lo) (by omega)
    rw [show hi-(hi-lo) = lo by omega] at rel
    rw [←eq]
    exact ⟨rel.row,rel.live.drop,rel.ok⟩

theorem replayEq {result : Frame}
    (hc : Chain (segment cost fits scale stride gap) stop emptyFrame result) :
    let direct := sweep cost fits scale stride gap stop emptyFrame stop
    result.2.2 = direct.2.2 ∧ roots scale stride gap result = roots scale stride gap direct := by
  have init : Related (stop+gap) emptyFrame (atRow cost fits scale stride gap stop stop) := by
    rw [atRow,Nat.sub_self]
    exact ⟨rfl,.nil,rfl⟩
  have h := chainRel cost fits scale stride gap stop hc (Nat.le_refl _) init
  simp only [atRow,Nat.sub_zero] at h
  refine ⟨h.ok,?_⟩
  simp only [roots,h.row,(h.live.filtered 1024).collected stride 0 0]

#print axioms replayEq
end Uniform2754.SideEval.Wide
