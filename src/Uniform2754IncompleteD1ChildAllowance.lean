import Uniform2754IncompleteD1LeafPrice

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

variable {n j t : ℕ} {k : Fin 3} {u : Frame n j}
variable (e : Frame.Exposure k t u) (z : TurnCase n) (price : Price)
variable (c : Choice n) (move : Move)

def payment :=
  let r := rowFor k n j
  let s := u.state.reset r t
  z.fee e.waiting (rebate r t s) * released r t s c

def paidChild (F : Fin n → ℕ) (x : Ticket) (b : Trace n j) :=
  let r := rowFor k n j
  let s := u.state.reset r t
  let m := marksFor e z
  child e z x b c (target r t s m move)
    (u.factor * payment e z c * multiplier price r t s m move / spent F c)

def leafCost (d : Fin n → ℕ) : Budget :=
  let r := rowFor k n j
  let s := u.state.reset r t
  fun f => turnScale e z * (pinRate k t d c * released r t s c *
    actionValue price r t f s (marksFor e z) move)

theorem paymentNN : 0 ≤ payment e z c :=
  mul_nonneg (turnFeeNN _ _ _) (releasedNN _ _ _ _)

theorem leafNN (d : Fin n → ℕ) (nn : 0 ≤ u.factor) (f : State → ℚ) (hf : ∀ s, 0 ≤ f s) :
    0 ≤ leafCost e z price c move d f := by
  have hn : 0 ≤ pinRate k t d c := by
    cases c <;> simp only [pinRate,rate] <;> positivity
  exact mul_nonneg (turnScaleNN e z nn) (mul_nonneg (mul_nonneg hn (releasedNN _ _ _ _))
    (actionValueNN _ _ _ _ _ _ _ hf))

theorem childAllowance (F d : Fin n → ℕ) (x : Ticket) (b : Trace n j)
    (nn : 0 ≤ u.factor) (pos : ∀ i, 1 ≤ F i)
    (live : ∀ i ∈ affected c, Dormant k x j (z.lanes e.waiting u.H e.activeSet t i)
      (d i) (F i) ∧ d i ≤ t)
    (lt : c ≠ .idle → t < j) (hi : j < 44)
    (diff : ∀ l o, c = .pair l o → l ≠ o)
    (f : State → ℚ) (hf : ∀ s, 0 ≤ f s) :
    Frame.allowance (paidChild e z price c move F x b) f ≤ leafCost e z price c move d f := by
  let r := rowFor k n j
  have bound := pinBound (parentTurn u.P t z.parent) _ x c d F live lt hi diff
  have le := actionAllowance price r t f (u.state.reset r t) (marksFor e z) move hf
    (mul_nonneg nn (paymentNN e z c)) (spentPos F pos c) bound
  refine le.trans (le_of_eq ?_)
  simp only [leafCost,turnScale,payment,r]
  ring

#print axioms childAllowance
#print axioms leafNN
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
