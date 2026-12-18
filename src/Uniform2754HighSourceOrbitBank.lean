import Uniform2754HighSourceOrbitShuffle
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

theorem avgFinite {X I : Type} [Fintype X] (S : Finset I) (a : I → X → ℚ) :
    avg (fun x => ∑ i ∈ S,a i x) = ∑ i ∈ S,avg (a i) := by
  unfold avg
  rw [sum_comm,sum_div]

variable {s : Shape} {f : FrameOf} {k : Fin 3} {t lag : ℕ} {e : Weights}
    (c : Choices s f k t lag e)

def payout (x : Bucket 3) := (∑ g,∑ a,offer c a g x) / copies e

theorem payoutNN (x : Bucket 3) : 0 ≤ payout c x :=
  div_nonneg (sum_nonneg fun g _ => sum_nonneg fun a _ => offerNN c a g x) (by positivity)

theorem payoutAvg (he : e ∈ Joint.terms) : avg (payout c)=c.actual := by
  apply mul_left_cancel₀ (show (copies e:ℚ)≠0 by exact_mod_cast (copiesPos e).ne')
  rw [←fullAverage c he,←avgMultiple]
  congr 1
  funext x
  exact mul_div_cancel₀ _ (show (copies e:ℚ)≠0 by exact_mod_cast (copiesPos e).ne')

theorem earns (he : e ∈ Joint.terms) (sym : symmetric c) (x : Bucket 3)
    (a : Fin c.count) (g : Fin 6)
    (ok : booked c.P (c.L a) (c.A a) g x) : c.w a ≤ payout c x := by
  apply (le_div_iff₀ (by exact_mod_cast copiesPos e : (0:ℚ)<copies e)).mpr
  rw [mul_comm]
  exact supports c he x _ (orderedWitness c sym x _ a g le_rfl ok)

variable (r : ℕ) (b : ∀ s, Choices s f k t lag e)

def fee (x : Bucket 3) := collect r fun s => payout (b s) x

theorem feeNN (x : Bucket 3) : 0 ≤ fee r b x := by
  unfold fee collect
  split
  · exact add_nonneg (payoutNN _ _) (add_nonneg (payoutNN _ _) (payoutNN _ _))
  exact add_nonneg (payoutNN _ _) le_rfl

theorem feeBound (x : Bucket 3) (m : s=.full ∨ r=0) : payout (b s) x ≤ fee r b x := by
  have a := payoutNN (b .full) x
  have l := payoutNN (b .left) x
  have z := payoutNN (b .right) x
  unfold fee collect
  split
  · cases s <;> linarith
  rw [m.resolve_right (by assumption)]
  exact le_add_of_nonneg_right le_rfl

theorem feeAvg (he : e ∈ Joint.terms) : avg (fee r b)=collect r (fun s => (b s).actual) := by
  have add (x y : Bucket 3 → ℚ) : avg (fun a => x a + y a) = avg x + avg y := by
    unfold avg
    rw [sum_add_distrib,add_div]
  unfold fee
  by_cases m : r=0
  · simp only [collect,m,if_true]
    rw [add,add]
    simp only [payoutAvg _ he]
  simp only [collect,if_neg m,add_zero]
  exact payoutAvg (b .full) he
#print axioms feeAvg
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
