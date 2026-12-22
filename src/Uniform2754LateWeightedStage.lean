import Uniform2754LateWeightedFactor

/-! Coefficients for a fixed number of survivors and a fixed pending mode. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted


structure Stage where
  A : Tariff
  r : Row
  t : ℕ
  D : Grid
  k : ℕ
  p : Bool
  d : ℕ
  f : Bool

def stage (A : Tariff) (r : Row) (t : ℕ) (D : Grid) (s : State) (d : ℕ) : Stage :=
  ⟨A,r,t,D,s.center,s.pending,d,seen r t s⟩

namespace Stage
variable (B : Stage)

def P := phi B.r B.t B.D.L
def discounted := decide (B.r.last ≤ B.t+8) && !B.f
def go := child B.A B.r B.t B.D B.k B.d B.f

def weight (n b : ℕ) := B.P ^ (B.k + 2*B.p.toNat - n) * b / (2:ℚ)^(B.k+2)

def near (n : ℕ) :=
  (B.P * B.go n false B.p true .skip + B.go (n+1) false B.p true .join)/2

def far (n : ℕ) :=
  B.P * (B.go n false B.p true .skip/2 +
    B.go n false true true .leave / 2^(B.discounted && !B.p).toNat)

def pair (n : ℕ) := B.go n true B.p true .skip

structure Good : Prop where
  ok : B.A.Good
  gd : B.D.Good

variable {B}
theorem Good.go_nn (h : B.Good) (n : ℕ) (p extra fresh : Bool) (a : Check) :
    0 ≤ B.go n p extra fresh a := child_nn h.ok h.gd _ _ _ _ _ _ _ _

theorem Good.weight_nn (h : B.Good) (n b : ℕ) : 0 ≤ B.weight n b := by
  have hp : 0 < B.P := phi_pos h.gd.l
  unfold weight
  positivity

theorem Good.near_nn (h : B.Good) (n : ℕ) : 0 ≤ B.near n := by
  have hp : 0 < B.P := phi_pos h.gd.l
  have a := h.go_nn n false B.p true .skip
  have b := h.go_nn (n+1) false B.p true .join
  unfold near
  positivity

theorem Good.far_nn (h : B.Good) (n : ℕ) : 0 ≤ B.far n := by
  have hp : 0 < B.P := phi_pos h.gd.l
  have a := h.go_nn n false B.p true .skip
  have b := h.go_nn n false true true .leave
  unfold far
  positivity

theorem Good.pair_nn (h : B.Good) (n : ℕ) : 0 ≤ B.pair n :=
  h.go_nn n true B.p true .skip

end Stage

theorem discounted_eq (A : Tariff) (r : Row) (t : ℕ) (D : Grid) (s : State) (d : ℕ) :
    (stage A r t D s d).discounted = rebate r t s := by
  apply Bool.eq_iff_iff.mpr
  simp [stage,Stage.discounted,seen,rebate_spec]
  intro _
  exact decide_eq_true_iff

#print axioms Stage.Good.far_nn
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
