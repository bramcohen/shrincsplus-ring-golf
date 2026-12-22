import Uniform2754LateWeightedChannel

/-! Apply shifted-average growth to one possible move. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted


def gate (all : Bool) (k i : ℕ) (x : ℚ) := if all && i != k then 0 else x

namespace Stage
def flow (B : Stage) (m j : ℕ) (p extra fresh : Bool) (a : Check)
    (all : Bool) (k i : ℕ) :=
  (B.atK k).weight (nextCount i m) (B.mult m) *
    gate all k i ((B.atK k).go (nextCount i m+j) p extra fresh a)

variable {B : Stage} {r R : ℚ} {m : ℕ}

theorem Tail.flow (h : B.Tail r R) (hm : (m == 2).toNat ≤ 2*B.p.toNat)
    (j : ℕ) (p extra fresh : Bool) (a : Check) (all : Bool) :
    Grows R (B.flow m j p extra fresh a all) := by
  let f := B.nextFlag extra fresh
  let c := (m == 2).toNat + j
  have v := h.growth p f
  have pos : 0 < B.P := phi_pos h.gd.l
  have nn : ∀ i, 0 ≤ B.channel p f i := fun i => h.gd.v i p 0 f
  have avg : Grows R (fun k i => gate all k i (averaged B.P c (B.channel p f) k i)) := by
    cases all
    · exact v.averaged_bound pos.le nn h.pos h.cap c
    · refine (v.last_bound pos.le nn h.pos h.cap c).congr ?_
      intro k _ i _
      by_cases e : i = k <;> simp [gate,e]
  have coef : 0 ≤ B.P^(2*B.p.toNat-(m == 2).toNat) * B.mult m / 4 := by positivity
  refine ((avg.scale (h.toGood.fee_nn extra fresh a)).scale coef).congr ?_
  intro k hk i hi
  unfold Stage.flow
  rw [weight_eq B hi hm,large_go B hk]
  have eq : nextCount i m + j = c+i := by unfold nextCount c; omega
  rw [eq]
  unfold gate averaged f
  split <;> ring

#print axioms Tail.flow
end Stage
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
