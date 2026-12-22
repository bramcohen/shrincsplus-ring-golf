import Uniform2754IncompleteD1SplitClass

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem markPricePerm {xs ys : List ℕ} (h : xs.Perm ys) (t : ℕ) (last : Bool) :
    rankPrice t last xs = rankPrice t last ys := by
  have e : xs.isEmpty = ys.isEmpty := by
    cases xs <;> cases ys <;> first | rfl | simp at h
  unfold rankPrice
  dsimp only
  rw [e,rankPermutation h,h.length_eq]

theorem updatePerm {m n : Marks} (h : (m.active ++ m.retired).Perm (n.active ++ n.retired))
    {check : Check} (notOld : check ≠ .old) (k bit : ℕ) :
    let x := m.update k bit check
    let y := n.update k bit check
    (x.active ++ x.retired).Perm (y.active ++ y.retired) := by
  cases check with
  | old => contradiction
  | skip => exact h
  | join => exact h.cons bit
  | leave =>
    exact List.perm_middle.trans ((h.cons bit).trans List.perm_middle.symm)

theorem closeReward {r : Row} {t : ℕ} (close : closing r t = true)
    (f : State → ℚ) (s : State) {m : Marks} (mem : m ∈ splitMarks s.marks.active)
    {a : ℕ} (bound : a ≤ s.center - s.marks.active.length)
    (size : s.marks.active.length ≤ s.center)
    (mode : ℕ) {v : Move} (move : v ∈ moves r t s (a+m.active.length) 1 mode)
    (test : t = r.last → a+m.active.length = s.center) :
    reward rankPrice r t f s {m with retired := m.retired ++ s.marks.retired} v =
      reward rankPrice r t f s s.marks v := by
  obtain ⟨perm,all⟩ := splitClass mem
  by_cases same : a+m.active.length = s.center
  · obtain ⟨e,g⟩ := all (by omega)
    simp only [e,g,List.nil_append]
  have no := oldRequires (fun h => same (test h)) same move
  let n := {m with retired := m.retired ++ s.marks.retired}
  have hp : (n.active ++ n.retired).Perm (s.marks.active ++ s.marks.retired) := by
    simpa only [n,List.append_assoc] using perm.append_right s.marks.retired
  have eq := markPricePerm (updatePerm hp no s.center (2^(t%4))) t (t == r.last)
  simp only [reward,amount,multiplier,target,close,if_true,updated]
  rw [eq]

#print axioms closeReward
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
