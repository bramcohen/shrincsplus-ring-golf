import Uniform2754LateWeightedDirect

/-! A pending pair gives three modes, of which only the first serves. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted


def serves (p : Bool) (m : ℕ) := p && m == 0
def nextCount (i m : ℕ) := i + (m == 2).toNat

def multiplier4 (p f : Bool) (m : ℕ) : ℕ :=
  if p then
    if serves p m then (if f then 3 else 12) else (if f then 1 else 3)
  else 4

def idleOn (r : Row) (t k : ℕ) (p : Bool) (m : ℕ) :=
  t == r.last || serves p m || k != 0

def idleTest (r : Row) (t k i : ℕ) (p : Bool) (m : ℕ) :=
  if t == r.last || (!serves p m && i == k) then Check.old else Check.skip

def idleMoves (r : Row) (t : ℕ) (s : State) (i m : ℕ) :=
  if idleOn r t s.center s.pending m then
    [Move.mk (nextCount i m) false 0 s.pending (idleTest r t s.center i s.pending m)
      (1 * multiplier4 s.pending (rebate r t s) m) (s.center+2) false]
  else []

def Stage.idle (B : Stage) (i m : ℕ) :=
  if idleOn B.r B.t B.k B.p m then
    B.go (nextCount i m) false B.p false (idleTest B.r B.t B.k i B.p m)
  else 0

def Stage.mult (B : Stage) (m : ℕ) := multiplier4 B.p B.discounted m

theorem moves_eq (r : Row) (t : ℕ) (s : State) (i m : ℕ) :
    moves r t s i 1 m = if t == r.last then idleMoves r t s i m else
      idleMoves r t s i m ++ [false,true].flatMap (activate r t s i (nextCount i m)
        (1 * multiplier4 s.pending (rebate r t s) m)) := by rfl

variable {A : Tariff} {D : Grid} {s : State} {r : Row} {t i m : ℕ}

theorem next_le (hi : i ≤ s.center) (hm : m ∈ modes s) : nextCount i m ≤ s.busy := by
  unfold nextCount
  by_cases md : m = 2
  · subst m
    cases e : s.pending <;> simp [modes,State.busy,e] at hm ⊢
    omega
  · rw [beq_eq_false_iff_ne.mpr md]
    simp [State.busy]
    omega

theorem idle_sum (gd : D.Good) (le : t ≤ r.last) (h : Valid r t s)
    (small : nextCount i m ≤ s.busy) (d : ℕ)
    (all : ∀ w ∈ idleMoves r t s i m, Reach r t s w) :
    let B := stage A r t D s d
    ((idleMoves r t s i m).map (cost A r t D s d)).sum =
      common A r t D s * B.weight (nextCount i m) (B.mult m) * B.idle i m := by
  dsimp only
  unfold idleMoves at all ⊢
  unfold Stage.idle Stage.mult
  rw [discounted_eq]
  split at all
  next yes =>
    rw [if_pos yes,List.map_singleton,List.sum_singleton,cost,
      factor gd le h (all _ (.head _)) d small (used := 0) rfl]
    dsimp only [stage,Stage.weight,Stage.go,Stage.P,residual,State.busy]
    erw [if_pos yes,Nat.one_mul]
    ring
  next no =>
    rw [if_neg no,List.map_nil,List.sum_nil]
    dsimp only [stage]
    erw [if_neg no,mul_zero]

#print axioms idle_sum
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
