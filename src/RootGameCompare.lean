import RootGameEarly
import RootGameQuotient
namespace Short2755.Primary.RootGame
open Windows Credit Coverage RateAudit Finset
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 10000

-- Both a conditional increment proof and a terminal factorial-moment
-- proof can supply this field. Only the final count enters the score.
def terminalCost {I : Type} (n : I → ℕ) (w : Row) (z : I → ℚ) (i : I) :=
  if w.cap < n i then (1:ℚ) else 2*(n i : ℚ)*z i

structure TerminalCount {I : Type} [Fintype I] (μ : Law I) (q : ℕ) where
  n : I → ℕ
  bounded : ∀ i, n i ≤ q
  bound : ∀ {w : Row}, OK .equal w → ∀ z : I → ℚ,
    μ.ev (fun i => (z i)^2) ≤ w.second → w.lo ≤ q → q ≤ w.hi →
    μ.ev (terminalCost n w z) ≤ q*early131 w

def Count.terminal {I : Type} [Fintype I] {μ : Law I} {q : ℕ} (c : Count μ q) :
    TerminalCount μ q where
  n := c.n q
  bounded := by
    intro i
    have h (j : ℕ) (hj : j ≤ q) : c.n j i ≤ j := by
      induction j with
      | zero => exact (c.zero i).le
      | succ j ih =>
        have m := ih (by omega)
        rcases c.step j hj i with e|e <;> omega
    exact h q le_rfl
  bound := fun ok z hz lo hi => earlyBound c ok z hz lo hi

#print axioms Count.terminal

-- The joint sample may include the key, the tape, and auxiliary randomness.
-- A weak/dead charge can cover an exceptional part of the sample space.
structure Trial (I : Type) [Fintype I] (q : ℕ) where
  tape : Tape I
  light : I → ℚ
  extra : I → ℚ
  weak : I → ℚ
  dead : I → ℚ
  weakMean : tape.ev weak ≤ 3*Alt131.c/2^24
  deadMean : tape.ev dead ≤ 1/2^160
  count : TerminalCount tape.toLaw q
  earlyScore : I → ℚ

variable {I : Type} [Fintype I] {q : ℕ} (a : Trial I q)

def main (i : I) :=
  floorQ*q + (1-(1-(a.tape.mx i-floorQ))^q) + (q:ℚ)*a.weak i + 2*a.dead i

theorem mainBound {w : Row} (ok : OK .equal w) (lo : w.lo ≤ q)
    {r : Raw} (ready : Flex.Ready w r) (mom : Moments a.tape r a.light a.extra) :
    a.tape.ev (main a) ≤ tier*(q*tape131 .equal w)+2/2^160 := by
  have strong := a.tape.strong ok lo ready (meanBound _ _ _ _ mom _ ready)
  have weak := mul_le_mul_of_nonneg_left a.weakMean (Nat.cast_nonneg q)
  have h := mul_le_mul_of_nonneg_left ok.2.2.2.2.2.2.2.2.1 (Nat.cast_nonneg q : 0 ≤ (q:ℚ))
  unfold main
  rw [add,add,mul,mul]
  unfold Tape.cost at strong
  unfold tier
  linarith only [strong,weak,h,a.deadMean]

-- These are pointwise contributions on one joint law. The residual can vary
-- with the history. Its expectation is charged separately.
def upper (w : Row) (residual : I → ℚ) (i : I) :=
  biasFactor * (main a i + (tier*terminalCost a.count.n w a.earlyScore i + 1/2^160) +
    residual i) + floorQ

def leftOver (q : ℕ) : ℚ := (q*half131 + 1/2^366) + 33/10/2^130

theorem average {w : Row} {residual : I → ℚ}
    (hr : a.tape.ev residual ≤ leftOver q) :
    a.tape.ev (upper a w residual) ≤
      combined131 q (a.tape.ev (main a)) (a.tape.ev (terminalCost a.count.n w a.earlyScore)) := by
  unfold upper combined131
  rw [add,mul,add,add,add,mul,const,const]
  unfold leftOver at hr
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by unfold biasFactor; positivity)
  linarith only [hr]

structure Link (p : ℚ) (w : Row) (r : Raw) : Prop where
  moment : Moments a.tape r a.light a.extra
  earlySecond : a.tape.ev (fun i => (a.earlyScore i)^2) ≤ w.second
  reduction : ∃ (y : ℕ) (f : ℕ → Fin 5 → ℚ) (out residual : I → ℚ),
    (∀ u j, 0 ≤ f u j) ∧ p ≤ uniform y f ∧
    Alt131.Bucket.rectangle f ≤ a.tape.ev out ∧
    (∀ i, out i ≤ upper a w residual i) ∧ a.tape.ev residual ≤ leftOver q

theorem compare {p : ℚ} {w : Row} {r : Raw} (h : Link a p w r)
    (ok : OK .equal w) (lo : w.lo ≤ q) (hi : q ≤ w.hi) (ready : Flex.Ready w r) :
    ∃ t e : ℚ, p ≤ allowance * combined131 q t e ∧
      t ≤ tier*(q*tape131 .equal w)+2/2^160 ∧ e ≤ q*early131 w := by
  obtain ⟨y,f,out,residual,hf,hp,hr,ho,hs⟩ := h.reduction
  rw [quotient] at hp
  exact ⟨_,_,viaRectangle y f hf hp
    (hr.trans ((mono a.tape.toLaw ho).trans (average a (w:=w) hs))),
    mainBound a ok lo ready h.moment,a.count.bound ok _ h.earlySecond lo hi⟩

-- Any construction of the raw record can use this comparison.
theorem close (q : ℕ) (low : 761376 ≤ q) (high : q ≤ 2^127) (p : ℚ)
    (raw : Row → Raw) (inputs : ∀ w ∈ tightTable, Flex.Bounds w (raw w))
    (game : ∀ w ∈ tightTable, w.lo ≤ q → q ≤ w.hi →
      ∃ (I : Type) (inst : Fintype I) (a : @Trial I inst q), @Link I inst q a p w (raw w)) :
    p ≤ q * (Flex.tighter/2^127) := by
  apply Flex.closeTighter q low high p raw inputs
  intro w hw lo hi ready _ _
  obtain ⟨I,inst,b,hb⟩ := game w hw lo hi
  exact compare b hb (checked .equal w hw) lo hi ready
#print axioms compare
#print axioms close
end
end Short2755.Primary.RootGame
