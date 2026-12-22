import Uniform2754IncompleteSideReady

namespace Uniform2754.SideEval.Wide.Lane
variable {p : Lane} {result : Frame}

def checked (p : Lane) (z : Frame) :=
  Chain (segment p.cost p.fits p.seed (p.t*p.w) p.gap) p.last emptyFrame z ∧
    z.2.2 = true

def outputs (p : Lane) (z : Frame) := roots p.seed (p.t*p.w) p.gap z

theorem readyAtZero (ok : p.Valid) (done : p.checked result) :
    p.Ready 0 (p.row 0) ∧ p.outputs result = p.outputs (p.row 0) := by
  have e := replayEq _ _ _ _ _ _ done.1
  have flag : (p.row 0).2.2 = true := e.1.symm.trans done.2
  exact ⟨rowReady ok (Nat.zero_le _) flag,e.2⟩

theorem firstRoot (ok : p.Valid) (done : p.checked result) :
    evaluate start p.f p.gap p.stop p.scale ≤
      digit p.w (p.stop*p.t+p.k) (p.outputs result).1 := by
  obtain ⟨ready,e⟩ := readyAtZero ok done
  rw [e]
  exact ready.covers (Nat.zero_le _) 0 (by simp [floorAt])

theorem secondRoot (ok : p.Valid) (done : p.checked result)
    (unused : ∀ v, p.f 1024 v = 0) :
    evaluate start p.f p.gap p.stop p.scale ≤
      digit p.w (p.stop*p.t+p.k) (p.outputs result).2 := by
  obtain ⟨ready,e⟩ := readyAtZero ok done
  rw [e]
  let ys := (p.row 0).2.1.filter fun u => u.1 != 1024
  have sub : ys.Sublist (p.row 0).2.1 := List.filter_sublist
  have ord : Ordered start ys := ready.active.sorted.sublist sub
  have len : ys.length ≤ p.last := Nat.le_trans sub.length_le ready.active.len
  have bd (u) (hu : u ∈ ys) := ready.active.limited u (sub.subset hu)
  have cover : p.Covers 0 ys := by
    intro b lo hi reach pos
    obtain ⟨z,hz,pay⟩ := ready.active.covers b lo hi reach pos
    have ne : b ≠ 1024 := by
      intro eq
      subst b
      simp [charge,unused] at pos
    exact ⟨z,List.mem_filter.mpr ⟨hz,by simp [ne]⟩,pay⟩
  have h := readCover ok ord len bd cover (Nat.zero_le _) 0 (by simp [floorAt])
  simpa [read,original,stateAt,evaluate,outputs,roots,items,index,floorAt,ys] using h

#print axioms firstRoot
#print axioms secondRoot
end Uniform2754.SideEval.Wide.Lane
