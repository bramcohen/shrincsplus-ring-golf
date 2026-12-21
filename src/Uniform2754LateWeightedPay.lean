import Uniform2754LateWeightedCap
import Uniform2754LateWeightedBackward

/-! A table needs to pay for the reset only on the boundary date. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted


variable {A : Tariff} {D E : Grid} {s u : State} {r : Row} {t d i : ℕ}
  {z R v e : ℚ}

theorem stage_size (A : Tariff) (r : Row) (t : ℕ) (D : Grid) (s : State) (d : ℕ) :
    r.lanes-s.busy ≤ (stage A r t D s d).slots := by
  simp only [stage,Stage.slots,State.busy]
  omega

theorem stage_pay (le : t ≤ r.last) (h : Valid r t s)
    (tail : (stage A r t D s d).Tail z R) (hv : 0 ≤ v) (he : 0 ≤ e)
    (ck : (stage A r t D s d).Checked v e i) (hl : E.L = D.L*(1+e)) :
    mix s.center (quote r t s d (value A r (t+1) D)) ≤
      common A r t E s * (R^(s.center-5)*v) := by
  have ok : A.Good := tail.ok
  have gd : D.Good := tail.gd
  refine (full_sum ok gd le h (stage_size A r t D s d) d).trans ?_
  unfold common stamp
  rw [hl,←mul_assoc _ _ (D.L^_),←mul_assoc _ _ ((D.L*(1+e))^_),
    mul_assoc _ (D.L^_),mul_assoc _ ((D.L*(1+e))^_)]
  have nn : 0 ≤ (if t < r.start then (1:ℚ) else A.U^s.count) := by
    have := ok.u
    split <;> positivity
  exact mul_le_mul_of_nonneg_left (tail.pay hv he ck (inactive r t s))
    (mul_nonneg (mul_nonneg ok.c (tags_nn ok _)) nn)

def crossing (r : Row) (t : ℕ) (U : ℚ) (k : ℕ) (p : Bool) :=
  if t = r.start then U^(k+2*p.toNat) else 1

theorem reset_pay (ok : A.Good) (ge : E.Good) (eq : u.reset r t = s)
    (cover : crossing r t A.U u.center u.pending * v ≤
      E.V u.center u.pending d (seen r t u)) :
    common A r t E s * v ≤ value A r t E {u with marks := {}} d := by
  subst s
  have flag : (u.reset r t).flags = u.flags := by unfold State.reset; split <;> rfl
  unfold common
  rw [flag,entry_reset,←mul_assoc _ (entry r t u A.U E.L),mul_assoc _ _ v]
  have hu := ok.u
  have hl := ge.l
  have nn : 0 ≤ entry r t u A.U E.L := by unfold entry; split <;> positivity
  exact mul_le_mul_of_nonneg_left cover (mul_nonneg (mul_nonneg ok.c (tags_nn ok _)) nn)

#print axioms stage_pay
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
