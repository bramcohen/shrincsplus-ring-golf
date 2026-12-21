import Uniform2754LateWeightedPrice
import Uniform2754LateWeightedRoom

/-! The same affine envelope works for the first and second draws. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted


variable {U L : ℚ} {r : Row} {t d dist limit : ℕ} {s : State}

theorem rates_nn (hu : 1 ≤ U) (hl : 1 ≤ L) :
    0 ≤ (rates r t U L d dist limit).plain ∧ 0 ≤ (rates r t U L d dist limit).old := by
  have lo := pt_nn r d dist true
  have hi := pt_nn r d dist false
  have ret : 0 ≤ if age r t ≥ limit then pt r d dist false else 0 := by
    split <;> simp [hi]
  have : 0 < L := by linarith
  have : 0 < U := by linarith
  unfold rates
  dsimp only
  by_cases e : t < r.start
  · simp only [if_pos e]
    exact ⟨lo,div_nonneg ret (by linarith)⟩
  · simp only [if_neg e]
    exact ⟨ret.trans (le_max_right _ _),mul_nonneg (by linarith) hi⟩

def combined (r : Row) (t : ℕ) (s : State) (U L : ℚ) (d dist limit : ℕ) :=
  draw r t s U L d dist limit false (s.slots r false) +
    draw r t s U L d dist limit true (s.slots r true)

theorem pool_price (hu : 1 ≤ U) (hl : 1 ≤ L) (h : Room r s)
    {y : ℕ} (size : r.lanes-s.busy ≤ y) :
    combined r t s U L d dist limit ≤
      (rates r t U L d dist limit).total y (min (inactive r t s) y) := by
  have nn := rates_nn (r := r) (t := t) (d := d) (dist := dist) (limit := limit) hu hl
  refine le_trans ?_ (Rates.grow nn.1 nn.2 size _)
  have eq : r.lanes-s.busy = s.slots r true + s.slots r false := by
    have := h.enough
    have := h.limit
    simp only [State.slots,if_true,Bool.false_eq_true,if_false]
    omega
  rw [combined,draw_old,draw_new,eq]
  by_cases e : t < r.start
  · have xs : inactive r t s = s.slots r false := by simp [inactive,e,State.slots]
    rw [if_pos e,if_pos e,xs,min_eq_left (Nat.le_add_left (s.slots r false) (s.slots r true)),Rates.expand _ _ _ (by omega)]
    simp only [rates,if_pos e,Nat.add_sub_cancel]
    exact le_of_eq (add_comm _ _)
  · simp only [rates,inactive,if_neg e]
    apply Rates.pool_bound hu (pt_nn _ _ _ _) (pt_le _ _ _)
    split
    · exact le_rfl
    · exact pt_nn _ _ _ _

#print axioms pool_price
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
