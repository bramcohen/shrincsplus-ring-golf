import Uniform2754TransportRebase
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Search
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 550
variable {K A : Type} (w : Layout K) (b c : Base) (T : Table) (d : Driver K A)

theorem rebase_returned (k : K) (e : Event) :
    w.returned c (changeBase b c T) k e = w.returned b T k e := by
  cases e <;> simp [returned,rebase_delivered]

theorem rebase_trial (p : K → Policy) (k : K) :
    w.trial (changeBase b c T) c p k = w.trial T b p k := by
  simp only [trial,rebase_chains]

variable [DecidableEq K]
theorem drive_ext (U : Table)
    (hc : ∀ k, w.chains U c k = w.chains T b k)
    (hr : ∀ k e, w.returned c U k e = w.returned b T k e)
    (n : ℕ) (cur : Cursor K A) : w.drive c U d n cur = w.drive b T d n cur := by
  induction n generalizing cur with
  | zero => rfl
  | succ n ih =>
    rw [drive,drive]
    cases h : d.next cur.state with
    | none => rfl
    | some k =>
      cases e : (cur.queues k).next <;>
        simp only [e,hc,move,hr,ih]

theorem rebase_drive (n : ℕ) (cur : Cursor K A) :
    w.drive c (changeBase b c T) d n cur = w.drive b T d n cur := by
  exact w.drive_ext b c T d _ (w.rebase_chains b c T) (w.rebase_returned b c T) n cur

variable {z : A} {n : ℕ} {out : Cursor K A} {choose : A → K → Half × Half}

theorem rebase_complete (g : w.Complete b T d z n out choose) :
    w.Complete c (changeBase b c T) d z n out choose :=
  ⟨(w.rebase_drive b c T d _ _).trans g.run,g.select⟩

private theorem winners_equal (l r : Winner)
    (eq : l.toAttempt.final = r.toAttempt.final)
    (same : l.chains = r.chains) (sel : l.selected = r.selected) :
    l.accepted = r.accepted := by
  have ext (x y : Accepted) (t : x.top = y.top) (lo : x.low = y.low)
      (ch : x.chosen = y.chosen) (q : x.quarters = y.quarters) (h : x.halves = y.halves) :
      x = y := by
    cases x; cases y
    congr 1
  exact ext _ _ (congrArg State.top eq) (congrArg State.low eq) sel
    (congrArg Chains.q same) (congrArg Chains.h same)

theorem rebase_components (g : w.Complete b T d z n out choose) (k : K) :
    (w.winners (changeBase b c T) c _ (w.projected_win c _ d
      (w.rebase_complete b c T d g)) k).accepted =
    (w.winners T b _ (w.projected_win b T d g) k).accepted := by
  apply winners_equal
  · exact (w.projected c _ d (w.rebase_complete b c T d g) k).trans (w.projected b T d g k).symm
  · exact w.rebase_chains b c T k
  · exact Eq.refl (choose out.state k)

#print axioms rebase_drive
#print axioms rebase_components
end
end Uniform2754.Menu.Transport.QueueSite.Layout
