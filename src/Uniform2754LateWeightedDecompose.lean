import Uniform2754LateWeightedWide

/-! Decompose the nonterminal large-count cost into five continuations. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted


namespace Stage

theorem cost_open (B : Stage) {m y x k i : ℕ} (hk : 5 ≤ k) (openDate : B.t ≠ B.r.last) :
    let near := B.lineCost B.t 2049 9 y x
    let far := B.lineCost B.t 1024 9 y x
    let inner := B.lineCost (B.t+1) 1024 8 y x
    let outer := B.lineCost (B.t+1) 1023 8 y x
    B.modeCost m y x k i =
      B.flow m 0 false B.p false .skip false k i +
      (B.P*(near+far)/2) * B.flow m 0 false B.p true .skip false k i +
      (near/2) * B.flow m 1 false B.p true .join false k i +
      (B.P*far/2^(B.discounted && !B.p).toNat) * B.flow m 0 false true true .leave false k i +
      (inner*outer) * B.flow m 0 true B.p true .skip true k i := by
  dsimp only
  have no := beq_eq_false_iff_ne.mpr openDate
  dsimp only [modeCost,mode]
  erw [if_neg (show ¬(B.t == B.r.last) = true by simp [no])]
  rw [Quad.eval_scale,Quad.eval_add,idle_large B hk]
  dsimp only [extra]
  rw [Quad.eval_add,Quad.eval_add,Quad.eval_scale,Quad.eval_scale,Quad.eval_scale,
    Rates.eval_line,Rates.eval_line,Rates.eval_cross]
  simp only [no,gate,flow,near,far,pair,atK,discounted,P,lineCost,rateAt,mult,
    Bool.false_and,Bool.true_and,Bool.false_eq_true,if_false,Nat.add_zero]
  by_cases e : i = k
  · subst i
    simp only [bne_self_eq_false,Bool.false_eq_true,if_false,if_true]
    unfold Quad.eval
    ring
  · have ne : (i != k) = true := by simpa using e
    simp only [ne,if_true,e,if_false]
    unfold Quad.eval
    ring

#print axioms cost_open
end Stage
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
