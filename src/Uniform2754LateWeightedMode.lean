import Uniform2754LateWeightedExtra
import Uniform2754LateWeightedIdle

/-! One quadratic per pending mode, including the special last date. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted


def Stage.mode (B : Stage) (i m y : ℕ) : Quad :=
  let n := nextCount i m
  let q : Quad := ⟨B.idle i m,0,0⟩
  (if B.t == B.r.last then q else q.add (B.extra i n y)).scale (B.weight n (B.mult m))

variable {A : Tariff} {D : Grid} {s : State} {r : Row} {t i m y : ℕ}

theorem active_sum (ok : A.Good) (gd : D.Good) (le : t ≤ r.last) (h : Valid r t s)
    (size : r.lanes-s.busy ≤ y) {n b : ℕ} (small : n ≤ s.busy) (d : ℕ)
    (all : ∀ w ∈ [false,true].flatMap (activate r t s i n b), Reach r t s w) :
    let B := stage A r t D s d
    ((([false,true].flatMap (activate r t s i n b)).map (cost A r t D s d)).sum) ≤
      common A r t D s * B.weight n b * (B.extra i n y).eval (min (inactive r t s) y : ℕ) := by
  dsimp only
  have good : (stage A r t D s d).Good := ⟨ok,gd⟩
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,
    List.sum_append] at all ⊢
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (extra_bound ok gd h.toRoom size d i n)
    (mul_nonneg (common_nn ok gd) (good.weight_nn n b)))
  rw [mul_add]
  exact add_le_add (activate_sum ok gd le h small d fun w hw => all w (List.mem_append_left _ hw))
    (activate_sum ok gd le h small d fun w hw => all w (List.mem_append_right _ hw))

theorem mode_sum (ok : A.Good) (gd : D.Good) (le : t ≤ r.last) (h : Valid r t s)
    (size : r.lanes-s.busy ≤ y) (d : ℕ) (hi : i ≤ s.center)
    (stop : t = r.last → i = s.center) (hm : m ∈ modes s) :
    let B := stage A r t D s d
    ((moves r t s i 1 m).map (cost A r t D s d)).sum ≤
      common A r t D s * (B.mode i m y).eval (min (inactive r t s) y : ℕ) := by
  dsimp only
  have small := next_le hi hm
  have all : ∀ w ∈ moves r t s i 1 m, Reach r t s w :=
    fun w hw => ⟨i,hi,stop,m,hm,hw⟩
  rw [moves_eq] at all ⊢
  unfold Stage.mode
  rw [Quad.eval_scale,←mul_assoc]
  split at all
  next yes =>
    rw [if_pos yes,idle_sum gd le h small d all]
    erw [if_pos yes]
    simp [Quad.eval]
  next no =>
    rw [if_neg no,List.map_append,List.sum_append,
      idle_sum gd le h small d (fun w hw => all w (List.mem_append_left _ hw))]
    erw [if_neg no]
    rw [Quad.eval_add,mul_add]
    refine add_le_add ?_ ?_
    · simp [Quad.eval]
    · have sum := active_sum ok gd le h size small d (b := 1*multiplier4 s.pending
        (rebate r t s) m) (i := i) (fun w hw => all w (List.mem_append_right _ hw))
      rw [Nat.one_mul] at sum
      unfold Stage.mult
      rw [discounted_eq,Nat.one_mul]
      exact sum

#print axioms mode_sum
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
