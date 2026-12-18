import Uniform2754OrdinaryHistoryOmitWhole
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset Partial.Flex.Wide.History2754
open Partial.Flex.Wide.History2754.Witness Partial.Flex.Wide.History2754.Witness.Discount
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 13000
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ} {g : H → Status}
    {F G : Paired.Local H}

def PrefixStep (u k b : ℕ) (Q : Paired.Local H) (i s : Bool) (g : H → Status) :=
  avg fun f => keepFee u b k (stencil b f) defer (fun _ => Q) i s g

theorem prefixMono (h : domain b g) (un : unique g) (i s : Bool)
    (le : ∀ l o v, domain (b+1) v → unique v → F l o v ≤ G l o v) :
    PrefixStep u k b F i s g ≤ PrefixStep u k b G i s g := by
  unfold PrefixStep
  apply avgMono
  intro f
  unfold keepFee
  refine sum_le_sum fun d _ => div_le_div_of_nonneg_right ?_ (by positivity)
  unfold jointSum
  refine sum_le_sum fun a _ => sum_le_sum fun e _ => sum_le_sum fun t _ => ?_
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => costPos ..)
  unfold kept
  split
  · exact mul_le_mul_of_nonneg_left (le _ _ _ (next h e) (retainUnique h un e)) (nonnegAvg _)
  exact le_rfl

structure Envelope (u k : ℕ) (d : Fin 4) (C : RowCost H) where
  price : ℕ → Paired.Local H
  exit : ∀ i s v, domain 7 v → unique v →
    (avg fun f => exitKept u k d C f i v) ≤ price 7 i s v
  step : ∀ b, b < 7 → ∀ i s v, domain b v → unique v →
    PrefixStep u k b (price (b+1)) i s v ≤ price b i s v

variable {d : Fin 4} {C : RowCost H} (E : Envelope u k d C)
theorem Envelope.bounds (a : ℕ) (ha : a ≤ 7) (i s : Bool) (v : H → Status)
    (r : domain (7-a) v) (t : unique v) :
    keptRoll u k d C a i s v ≤ E.price (7-a) i s v := by
  induction a generalizing i s v with
  | zero => exact E.exit i s v r t
  | succ a ih =>
    have eq : 7-(a+1)+1=7-a := by omega
    refine le_trans ?_ (E.step (7-(a+1)) (by omega) i s v r t)
    rw [eq]
    exact prefixMono r t i s (fun l o y h j => ih (by omega) l o y (eq ▸ h) j)

theorem Envelope.raw :
    rawKept u k d C ≤ normalized u false E.price := by
  unfold rawKept normalized numerator
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun K _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine E.bounds 7 le_rfl false false (rootGroup K) ?_ (rootsUnique K)
  intro j
  unfold rootGroup
  split <;> trivial
#print axioms Envelope.raw
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
