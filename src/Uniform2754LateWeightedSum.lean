import Uniform2754LateWeightedMode

/-! Combine modes and binomial thinning into a single quadratic. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted


def Quad.sum (l : List ℕ) (f : ℕ → Quad) :=
  (l.map f).foldr Quad.add ⟨0,0,0⟩

theorem Quad.eval_sum (l : List ℕ) (f : ℕ → Quad) (x : ℚ) :
    (Quad.sum l f).eval x = (l.map fun i => (f i).eval x).sum := by
  unfold Quad.sum
  induction l with
  | nil => simp [Quad.eval]
  | cons a l ih => simp only [List.map_cons,List.foldr_cons,Quad.eval_add,ih,List.sum_cons]

def Stage.survivor (B : Stage) (i y : ℕ) : Quad :=
  if B.t == B.r.last && i != B.k then ⟨0,0,0⟩ else
    Quad.sum (List.range (if B.p then 3 else 1)) (fun m => B.mode i m y)

def Stage.full (B : Stage) (y : ℕ) :=
  Quad.sum (List.range (B.k+1)) fun i =>
    (B.survivor i y).scale (choose B.k i)

theorem Stage.eval_full (B : Stage) (y x : ℕ) :
    (B.full y).eval x = mix B.k (fun i => (B.survivor i y).eval x) := by
  simp only [Stage.full,Quad.eval_sum,Quad.eval_scale,mix]

variable {A : Tariff} {D : Grid} {s : State} {r : Row} {t i y : ℕ}

theorem survivor_sum (ok : A.Good) (gd : D.Good) (le : t ≤ r.last) (h : Valid r t s)
    (size : r.lanes-s.busy ≤ y) (d : ℕ) (hi : i ≤ s.center) :
    quote r t s d (value A r (t+1) D) i ≤ common A r t D s *
      ((stage A r t D s d).survivor i y).eval (min (inactive r t s) y : ℕ) := by
  unfold quote Stage.survivor
  split
  next yes =>
    erw [if_pos yes]
    simp [Quad.eval]
  next no =>
    have stop : t = r.last → i = s.center := by
      intro e
      simpa [e] using no
    erw [if_neg no]
    rw [Quad.eval_sum,mul_list_sum,List.map_map]
    apply List.sum_le_sum
    intro m hm
    exact mode_sum ok gd le h size d hi stop hm

theorem full_sum (ok : A.Good) (gd : D.Good) (le : t ≤ r.last) (h : Valid r t s)
    (size : r.lanes-s.busy ≤ y) (d : ℕ) :
    mix s.center (quote r t s d (value A r (t+1) D)) ≤ common A r t D s *
      ((stage A r t D s d).full y).eval (min (inactive r t s) y : ℕ) := by
  rw [Stage.eval_full,←mix_mul]
  unfold mix
  apply List.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left
    (survivor_sum ok gd le h size d (Nat.le_of_lt_succ (List.mem_range.mp hi))) (by positivity)

#print axioms full_sum
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
