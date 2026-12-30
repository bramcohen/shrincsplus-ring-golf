import HeavyExpandCounts2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Contacts Batch Finset RankMask
open _root_.Alias29.Digest (Ticket)
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.JointPrice
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


variable {r : Row} {s : State} {cut : ℕ}

def GrowthOK (r : Row) (g : ℕ → ℚ) :=
  ∀ t ≤ r.last, ∀ s, Counts r s → step rankPrice r t pendingWeight s ≤ g t * pendingWeight s

theorem count_mono (h : Counts r s) (t : ℕ) (f : State → ℚ) (c : ℚ)
    (le : ∀ u, Counts r u → f u ≤ c * pendingWeight u) :
    step rankPrice r t f s ≤ c * step rankPrice r t pendingWeight s := by
  have pointwise (d : Transition) (hd : d ∈ expand r t s) :
      stepValue rankPrice r t s f d ≤ c * stepValue rankPrice r t s pendingWeight d := by
    unfold stepValue
    dsimp only
    rw [mul_left_comm c]
    exact mul_le_mul_of_nonneg_left (le _ (h.expand_ok t d hd)) (amount_nn _ _ _ _ _)
  unfold step
  generalize expand r t s = l at *
  induction l with
  | nil => simp
  | cons d ds ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,mul_add]
    exact add_le_add (pointwise _ (by simp))
      (ih fun a ha => pointwise a (List.mem_cons_of_mem _ ha))

theorem set_capacity (b : Budget r cut) (g : GrowthOK r b.growth)
    (A : Finset (Cell n)) {t : ℕ} (ht : t ≤ r.last+1) (s : State) (h : Counts r s) :
    onSet r A t s ≤ b.B t * pendingWeight s := by
  induction ht using Nat.decreasingInduction generalizing s with
  | self =>
    rw [b.finish]
    exact (end_two _ _ _).trans (le_mul_of_one_le_right (by norm_num) (weight_one _))
  | of_succ t le ih =>
    have ht : t ≤ r.last := by omega
    rw [set_step r A ht,b.back t ht,mul_assoc]
    exact (count_mono h t _ _ ih).trans
      (mul_le_mul_of_nonneg_left (g t ht s h) (b.nn _ (by omega)))

theorem funded_of_growth (b : Budget r cut) (g : GrowthOK r b.growth) (A : Finset (Cell n)) :
    Funded b A := by
  intro t ht v hv
  exact set_capacity b g A (by omega) v.1
    (reduced_ok r cut t v (List.mem_filter.mp hv).1)

#print axioms count_mono
#print axioms set_capacity
#print axioms funded_of_growth
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
