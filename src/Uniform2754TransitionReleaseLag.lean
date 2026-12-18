import Uniform2754TransitionReleaseFlags
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Release2754
open Contacts Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000
variable {H : Type} [Fintype H] [DecidableEq H] {b u : ℕ}
  {g : H → Status} {r : H → Choice}

variable {X : Type} {p : X → Path} {key : X → Fin u} {w : Path}
  {S : Finset X} {M : ℚ} {x : X} {a i rad : ℕ} {mark : Bool} {y : Choice}

theorem lag (old : History p key w S b M (.released a i rad mark))
    (hx : x ∈ S) (m : Choice.Matches (p x) w (4*b) y) (d : y.shape ≠ .dark) :
    8 + i + 1 ≤ 4*(b-a) + y.shape.first ∧
    (rad ≤ 2 → 10 + i ≤ 4*(b-a) + y.shape.first) ∧
    (rad ≤ 1 → 11 + i ≤ 4*(b-a) + y.shape.first) := by
  have no := (old.1 x hx).not.mpr (show Status.live (.released a i rad mark) ≠ true from Bool.false_ne_true)
  have z := (current w b m.1).1.not.mp no
  rw [←Choice.outset m] at z
  have back := (Choice.need m (incomingRuns d z)).1
  obtain ⟨_,lt,hi,av,rel,_⟩ := old.2
  let n := 4*b+y.shape.first-(4*a+i+1)
  have eq : 4*b+y.shape.first = 4*a+i+1+n := by unfold n; omega
  rw [eq] at back
  have l := ageDemand (rel x hx) back
  have narrow (h : rad ≤ 2) := ageNarrow (rel x hx) h back
  have := av.1
  unfold n at *
  refine ⟨by omega,fun h => ?_,fun h => ?_⟩
  · have := narrow h
    omega
  have := narrow (by omega)
  omega

theorem ageEligibility (old : History p key w S b M (.released a i rad mark))
    (hx : x ∈ S) (m : Choice.Matches (p x) w (4*b) y) (d : y.shape ≠ .dark) :
    2 ≤ b-a ∧ (b-a=2 →
        (i+1 ≤ y.shape.first ∧
         (rad ≤ 2 → i+2 ≤ y.shape.first) ∧
         (rad ≤ 1 → i=0 ∧ y.shape.first=3) ∧
         (y.shape.first < 2 → premium rad mark = 4))) := by
  have t := lag old hx m d
  have l := Run.span (Choice.valid m) d
  have z := old.2.2.2.2.1
  refine ⟨by omega,fun eq => ⟨by omega,by omega,by omega,fun h => ?_⟩⟩
  have v := z.1
  have rr : rad = 4 := by omega
  rw [premium,if_pos (z.2 rr (by omega)),rr]

theorem positiveBand (hu : Width u) (hb : b < 11) (pos : 0 < b)
    {s : Status} (old : History p key w S b M s) (hx : x ∈ S)
    (m : Choice.Matches (p x) w (4*b) y) :
    sideRate s u b (band s y) ≠ 0 := by
  rw [band]
  split
  · exact one_ne_zero
  rename_i e
  have d : y.shape ≠ .dark := fun q => e (Or.inr q)
  cases s with
  | centered => exact False.elim (e (Or.inl rfl))
  | pending =>
    have h : 0 < startRate u b := by
      by_cases h : 3 ≤ b
      · exact lt_of_lt_of_le (by norm_num) (oldEnough hu hb h)
      have t : 1 < u := by rcases hu with rfl|rfl|rfl <;> decide
      simp [startRate,num,den,show b≠0 by omega,show b≤2 by omega]
      rcases hu with rfl|rfl|rfl <;> norm_num
    exact h.ne'
  | released a i rad mark =>
    obtain ⟨l,t⟩ := ageEligibility old hx m d
    have h := old.2.2.2.2.1.1
    have nz : premium rad mark ≠ 0 := by unfold premium; split <;> omega
    simp only [sideRate,Status.live,Bool.false_eq_true,if_false,Status.rate,
      ne_eq,div_eq_zero_iff,Nat.cast_eq_zero,enter,if_neg (show ¬b-a≤1 by omega)]
    by_cases hi : 2 ≤ y.shape.first
    · simp [hi];split_ifs <;> simp [nz]
    by_cases ha : b-a = 2
    · simp [hi,ha,(t ha).2.2.2 (by omega)]
    simp [hi,ha];split_ifs <;> simp [nz]

#print axioms ageEligibility
#print axioms positiveBand
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Release2754
