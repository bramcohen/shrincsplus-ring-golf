import Uniform2754IncompleteSideRootBound
import Uniform2754IncompleteSideVectorRead

namespace Uniform2754.SideEval.Wide

/-- The frame at an intermediate cut can be reused for a boundary query. -/
def Snapshot (cost : Nat → Nat → Nat) (fits : Nat → Nat → Bool)
    (seed stride gap stop r : Nat) (s : Frame) :=
  r ≤ stop ∧ Related (r+gap) s (atRow cost fits seed stride gap stop r)

namespace Snapshot
variable {cost : Nat → Nat → Nat} {fits : Nat → Nat → Bool}
  {seed stride gap stop r lo : Nat} {s t : Frame}

theorem initial : Snapshot cost fits seed stride gap stop stop emptyFrame := by
  refine ⟨Nat.le_refl _,?_⟩
  rw [atRow,Nat.sub_self]
  exact ⟨rfl,.nil,rfl⟩

theorem advance (h : Snapshot cost fits seed stride gap stop r s) (le : lo ≤ r)
    (eq : segment cost fits seed stride gap lo r s = t) :
    Snapshot cost fits seed stride gap stop lo t := by
  have rel := sweepRel cost fits seed stride gap stop h.1 h.2 (r-lo) (Nat.sub_le _ _)
  rw [show r-(r-lo) = lo by omega] at rel
  rw [←eq]
  exact ⟨Nat.le_trans le h.1,rel.row,rel.live.drop,rel.ok⟩

theorem read (h : Snapshot cost fits seed stride gap stop r s) (a : Nat) :
    seed + tally a s.1 = seed + tally a (atRow cost fits seed stride gap stop r).1 := by
  rw [h.2.row]

end Snapshot

namespace Lane
variable {p : Lane} {b : Nat} {s : Frame}

theorem sample (h : Snapshot p.cost p.fits p.seed (p.t*p.w) p.gap p.last b s) :
    p.seed + tally (p.gap+1) s.1 = p.vector b (p.gap+1) :=
  h.read _

#print axioms sample
#print axioms Snapshot.advance
end Lane
end Uniform2754.SideEval.Wide
