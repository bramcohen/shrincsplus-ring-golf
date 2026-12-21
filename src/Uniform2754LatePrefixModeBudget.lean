import Uniform2754LatePrefixActivate

/-! Isolate the conditional budget after thinning and resolving any
pending pair. A terminal step has no fresh activations. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix

def idleMove (s : State) (next : ℕ) (test : Check) :=
  Move.mk next false 0 s.pending test 1 0 false

def idleCheck (r : Row) (t : ℕ) (s : State) (i mode : ℕ) :=
  if t == r.last || (!(s.pending && mode == 0) && i == s.center) then Check.old else .skip

def budget (r : Row) (t : ℕ) (s : State) (i mode : ℕ) (F : Move → ℚ) :=
  let next := i + (mode == 2).toNat
  let idle := if t == r.last || (s.pending && mode == 0) || s.center != 0 then
    F (idleMove s next (idleCheck r t s i mode)) else 0
  if t == r.last then idle else idle + sumTwo fun a => activation r t s i next a F

def scaleMode (r : Row) (t : ℕ) (s : State) (mode : ℕ) :=
  if s.pending then
    if s.pending && mode == 0 then (if rebate r t s then 3 else 12)
    else (if rebate r t s then 1 else 3)
  else 4

variable (s : State) (price : Price) (r : Row) (t : ℕ) (f : State → ℚ) (m : Marks)

theorem idle_sum (next w : ℕ) (test : Check) :
    normSum s price r t f m [Move.mk next false 0 s.pending test w (s.center+2) false] =
      (w:ℚ)/4 * resume price r t f s m (idleMove s next test) := by
  simp only [normSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    normalize_reward,←mul_assoc]
  rw [norm_idle]
  rfl

theorem moves_sum (i mode : ℕ) :
    normSum s price r t f m (moves r t s i 1 mode) =
      (scaleMode r t s mode : ℚ)/4 * budget r t s i mode (resume price r t f s m) := by
  have scale (q : ℚ) (g : Bool → ℚ) : q * sumTwo g = sumTwo (fun c => q * g c) :=
    mul_add _ _ _
  unfold moves budget scaleMode idleCheck
  dsimp only
  rw [Nat.one_mul]
  generalize (if s.pending then _ else 4) = w
  generalize (if t == r.last || (!(s.pending && mode == 0) && i == s.center) then
    Check.old else Check.skip) = test
  by_cases last : (t == r.last) = true
  · rw [if_pos last,if_pos last]
    simp only [last,Bool.true_or,if_true]
    exact idle_sum _ _ _ _ _ _ _ _ _
  · rw [if_neg last,if_neg last,norm_append,mul_add ((w:ℚ)/4)]
    congr 1
    · split
      · exact idle_sum _ _ _ _ _ _ _ _ _
      · simp
    · rw [norm_two,scale]
      exact congrArg sumTwo (funext fun a => activate_sum _ _ _ _ _ _ _ _ _ a)

#print axioms moves_sum
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
