import Alias29ContactsPairQuotes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset Batch
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 11500

def Checked (k : Fin 3) (q : ℕ) (seen : Bool) : Prop :=
  ∃ Q : Quotes (Fin q), Rows (Event.width k) Q ∧
    normalized (Event.width k) seen Q ≤ proposed k.val q / (2:ℚ)^192

theorem bound (k : Fin 3) (q : ℕ) (seen : Bool) (h : Checked k q seen) :
    occurrenceCost shallow k q + (if seen then occurrenceCost directHit k q else 0)
      ≤ targetPrice k q := by
  obtain ⟨Q,t,u⟩ := h
  exact (limit k q seen Q t).trans (mul_le_mul_of_nonneg_left u (Load.capPos _))

theorem tiers (k : Fin 3) (q : ℕ) (l : 28<q) (h : q<edgeCut k) :
    q ≤ tierAt k q ∧ tierAt k q < edgeCut k ∧ tierAt k (tierAt k q) = tierAt k q := by
  have t : ∀ k : Fin 3, ∀ i : Fin 74, 28 < i.val → i.val<edgeCut k →
      i.val ≤ tierAt k i.val ∧ tierAt k i.val < edgeCut k ∧ tierAt k (tierAt k i.val) = tierAt k i.val := by
    decide +kernel
  exact t k ⟨q,by unfold edgeCut at h;split_ifs at h <;> omega⟩ l h

theorem lowCharge (h : ∀ k : Fin 3, ∀ i : Fin 28, Checked k (i.val+1) false) :
    smallBill pairedRate ≤ 2197/10^6 := by
  apply le_trans _ lowBudget
  apply tableMono
  intro k i
  change occurrenceCost shallow k (i.val+1) ≤ _
  simpa only [Bool.false_eq_true,if_false,add_zero] using bound k _ false (h k i)

theorem largeCharge (h : ∀ k q, 28 < q → q < edgeCut k → tierAt k q=q → Checked k q true) :
    largeBill (during bothRate) ≤ 62/10^6 := by
  apply le_trans _ highBudget
  apply largeMonotone
  intro k q l _
  unfold during
  split
  · rename_i u
    obtain ⟨a,b,c⟩ := tiers k q l u
    exact (tier k q a).trans (bound k _ true (h k _ (l.trans_le a) b c))
  exact le_rfl
#print axioms lowCharge
#print axioms largeCharge
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
