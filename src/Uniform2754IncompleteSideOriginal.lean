import Uniform2754IncompleteSideCollect
import Uniform2754IncompleteSidePending
namespace Uniform2754.SideEval.Wide
variable (f : Nat → Nat → Nat) (gap stop scale : Nat)

def original (r : Nat) := stateAt start f gap stop scale r

theorem nextOriginal (r : Nat) (hr : r < stop) :
    original f gap stop scale r =
      step start f gap r (original f gap stop scale (r+1)) := by
  unfold original stateAt
  rw [show stop-r = stop-(r+1)+1 by omega,build,show stop-(stop-(r+1)+1) = r by omega]

theorem originalList (r : Nat) (hr : r ≤ stop) :
    ((original f gap stop scale r).pending.map Prod.fst).Nodup ∧
    ∀ e ∈ (original f gap stop scale r).pending,
      r < e.1 ∧ e.1 ≤ stop ∧ start e.1 ≤ r+gap ∧ e.2 = (original f gap stop scale e.1).row := by
  induction eqn : stop-r generalizing r with
  | zero => simp [original,stateAt,eqn,build]
  | succ k ih =>
    have lt : r < stop := by omega
    obtain ⟨uniq,members⟩ := ih (r+1) lt (by omega)
    rw [nextOriginal _ _ _ _ _ lt]
    have first : r+1 ∉ (original f gap stop scale (r+1)).pending.map Prod.fst := by
      intro h
      obtain ⟨e,he,eq⟩ := List.mem_map.mp h
      have := (members e he).1
      omega
    simp only [step]
    constructor
    · have distinct := List.nodup_cons.mpr ⟨first,uniq⟩
      exact distinct.sublist ((List.filter_sublist).map Prod.fst)
    intro e he
    obtain ⟨he,h⟩ := List.mem_filter.mp he
    have reach : start e.1 ≤ r+gap := of_decide_eq_true h
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨Nat.lt_succ_self _,lt,reach,rfl⟩
    obtain ⟨a,b,_,eq⟩ := members e he
    exact ⟨by omega,b,reach,eq⟩

def scalarTerm (r a : Nat) (e : Nat × Row) :=
  if a ≤ start e.1 then f e.1 (e.2.read (r+gap+1)) else 0

theorem originalValue (r a : Nat) (hr : r < stop) :
    (original f gap stop scale r).row.read a =
      total (scalarTerm f gap r a) (original f gap stop scale r).pending := by
  unfold original
  rw [rowEq _ _ _ _ _ _ hr,Row.read,Nat.zero_add]
  generalize (stateAt start f gap stop scale r).pending = xs
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    simp only [total,List.map_cons,List.sum_cons,tally,scalarTerm] at ih ⊢
    rw [ih]

#print axioms originalList
#print axioms originalValue
end Uniform2754.SideEval.Wide
