import Uniform2754HighSourceJointPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Contacts Batch Finset
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 14000

structure Choices (s : Shape) (f : FrameOf) (k : Fin 3) (t lag : ℕ) (e : Weights) where
  P : Prefix s f k t
  past : keeps P
  count : ℕ
  w : Fin count → ℚ
  nn : ∀ a, 0 ≤ w a
  L : Fin count → Fin 3 → Plan t
  A : Fin count → (Fin 3 → Option Trace) → Prop
  windows : ∀ a (u : Fin 3), suitable P lag e.1 e.2.1 e.2.2 u.val (L a u).stop

variable {s : Shape} {f : FrameOf} {k : Fin 3} {t lag : ℕ} {e : Weights}
def Choices.actual (c : Choices s f k t lag e) :=
  ∑ a, c.w a * normalized c.P (c.L a) (c.A a) e.1 e.2.1 e.2.2

def Choices.remaining (c : Choices s f k t lag e) :=
  prior c.P * ∑ a, c.w a * continuationFee (c.L a) (c.A a)

theorem Choices.term (c : Choices s f k t lag e) {v : ℚ} (h : c.remaining ≤ v) :
    c.actual ≤ v * charge s lag e.1 e.2.1 e.2.2 / (6*2048^3) := by
  have u := sumPrices c.P univ c.w c.L c.A c.past (fun i _ => c.nn i)
    (fun i _ j => c.windows i j)
  refine u.trans ?_
  calc
    _ = c.remaining * charge s lag e.1 e.2.1 e.2.2 / (6*2048^3) := by unfold remaining;ring
    _ ≤ _ := by gcongr

def collect (r : ℕ) (a : Shape → ℚ) :=
  a .full + if r=0 then a .left + a .right else 0

def contract (lag r : ℕ) (v : Weights → ℚ) :=
  (∑ e ∈ Joint.terms.toFinset, v e * numerator lag r e.1 e.2.1 e.2.2) / (6*2048^3)

theorem completeRows (r : ℕ) (v : Weights → ℚ)
    (c : ∀ s e, Choices s f k t lag e)
    (h : ∀ s e, e ∈ Joint.terms.toFinset → (s=.full ∨ r=0) → (c s e).remaining ≤ v e) :
    (∑ e ∈ Joint.terms.toFinset, collect r (fun s => (c s e).actual)) ≤ contract lag r v := by
  unfold contract
  rw [sum_div]
  apply sum_le_sum
  intro e m
  have a := (c .full e).term (h .full e m (.inl rfl))
  unfold collect numerator
  by_cases z : r=0
  · simp only [if_pos z,Nat.cast_add,mul_add,add_div]
    exact add_le_add a (add_le_add ((c .left e).term (h _ e m (.inr z)))
      ((c .right e).term (h _ e m (.inr z))))
  simpa only [if_neg z,add_zero] using a
#print axioms completeRows
#print axioms checked
#print axioms repriced
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
