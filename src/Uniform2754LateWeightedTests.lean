import Uniform2754LateWeightedArrange
import Uniform2754LateWeightedQuick

/-! Check a terminal price at every date, and the regular close on date three. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

namespace Rank

def fitsFast (c : Tree) (t : ℕ) (last : Bool) (v : Node) :=
  decide (readPrice c t last (v.marks.active ++ v.marks.retired) * base^(t%4+1) * 1000 ≤
    unit * v.credit * inflation (t/4))

def nodeTest (stop close : Tree) (t : ℕ) (v : Node) :=
  (v.stop (t%4)).all (fitsFast stop t true) &&
    (t%4 != 3 || (v.next (t/4) (t%4)).all (fitsFast close t false))

def part (stop close : Tree) (t : ℕ) (v : Node) :=
  (v.next (t/4) 1).all fun a =>
    (arranged a |>.next (t/4) 2).all fun w =>
      nodeTest stop close t (arranged w)

def fullTest (stop close : Tree) (t : ℕ) :=
  if t%4 == 3 then (walks (t/4) 1).all (part stop close t)
  else (walks (t/4) (t%4)).all (nodeTest stop close t)

theorem full_members {stop close : Tree} {t : ℕ} (h : fullTest stop close t)
    {v : Node} (hv : v ∈ layer (t/4) (t%4)) : nodeTest stop close t v := by
  rw [←walks_eq] at hv
  unfold fullTest at h
  split at h
  next eq =>
    rw [eq_of_beq eq,walks,walks] at hv
    obtain ⟨u,hu,hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
    obtain ⟨w,hw,hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
    have sub := List.all_eq_true.mp h _ hw
    unfold part at sub
    exact List.all_eq_true.mp (List.all_eq_true.mp sub _ ha) _ hz
  · exact List.all_eq_true.mp h _ hv

#print axioms full_members
end Rank
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
