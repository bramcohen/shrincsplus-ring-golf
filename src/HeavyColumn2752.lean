import HeavyThin2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Contacts Batch Finset RankMask
open _root_.Alias29.Digest (Ticket)
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.JointPrice
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


def oneSplit (r : Row) (t : ℕ) (s : State) (split : Marks) :=
  let anon := s.center - s.marks.active.length
  let m := {split with retired := split.retired ++ s.marks.retired}
  (List.range (anon+1)).flatMap fun a =>
    let i := a + m.active.length
    if t == r.last && i != s.center then [] else modeList r t s m i (choose anon a)

def commonPrice (r : Row) (t : ℕ) (s : State) :=
  factorAt s 1 * growth r t * (4 * pendingWeight s)

theorem one_split_le {r : Row} {s : State} (h : Counts r s) (t : ℕ) (m : Marks) :
    grossSum (oneSplit r t s m) ≤
      commonPrice r t s * 2^(s.center - s.marks.active.length) := by
  rw [← anon_count]
  unfold oneSplit
  apply flat_bound
  intro a
  dsimp only
  split
  · change (0:ℚ) ≤ _
    have hg := growth_nn r t
    have hw : 0 ≤ pendingWeight s := zero_le_one.trans (weight_one s)
    unfold commonPrice factorAt
    positivity
  · refine (modes_le h t _ _ _).trans_eq ?_
    unfold commonPrice factorAt
    rw [Nat.cast_one]
    ring

theorem column_le {r : Row} {s : State} (h : Counts r s) (t : ℕ) :
    grossSum ((splitMarks s.marks.active).flatMap (oneSplit r t s)) ≤
      growth r t * pendingWeight s := by
  let b := commonPrice r t s * 2^(s.center - s.marks.active.length)
  refine (flat_bound _ _ (fun _ => 1) b (fun m => ?_)).trans_eq ?_
  · rw [mul_one]
    exact one_split_le h t m
  · rw [thin_count]
    unfold b
    rw [mul_assoc,← pow_add,Nat.sub_add_cancel h.active]
    unfold commonPrice factorAt
    rw [Nat.cast_one,pow_add]
    field_simp
    <;> ring

theorem step_growth (r : Row) : GrowthOK r (growth r) := by
  intro t _ s h
  have bound : step rankPrice r t pendingWeight s ≤ grossSum (expand r t s) := by
    unfold step grossSum
    apply List.sum_le_sum
    intro d _
    exact gross_upper _ _ _ _
  refine bound.trans ((column_le (h.reset t) t).trans_eq ?_)
  unfold State.reset
  split <;> rfl

#print axioms one_split_le
#print axioms column_le
#print axioms step_growth
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
