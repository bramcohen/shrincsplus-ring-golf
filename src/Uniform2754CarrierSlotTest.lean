import Uniform2754CarrierSlotQuote

/-! A single Boolean comparison for one menu proves payment for all
count triples that fit the remaining load, including missing words. -/
namespace Uniform2754.CarrierSlot.Packed
open Polynomial IncompleteKronecker
noncomputable section
set_option maxHeartbeats 2400000

def test (u : Rule) (t : ℕ → Ticks) (g k : ℕ) (ws : List ℕ) : Bool :=
  decide (menuValue 1 u t 4 g < half) && decide (quoted 1 ws < radix) &&
    allPaid k (menuValue radix u t 4 g) (quoted radix ws)

theorem tested {u : Rule} {t : ℕ → Ticks} {g k : ℕ} {ws : List ℕ}
    (matchRate : Matches u t) (ok : Bounded u) (h : test u t g k ws = true)
    (i : Index) (load : i.1 ≤ k) :
    amount counts Entry.price (menu u 4 g) i * 2^52 ≤ amount tag (fun w => (fee w : ℚ)) ws i := by
  by_cases small : Small i
  · simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨lo,room⟩,paid⟩ := h
    have fit := lo.trans (by decide : half < radix)
    have low : read radix (menuValue radix u t 4 g) i < half := by
      rw [← eval_menu,read,kron_decode _ _ (by rwa [eval_menu])]
      rw [← eval_menu] at lo
      exact lt_of_le_of_lt (coeff_le_eval_one _ _) lo
    have le := allPaid_le paid i small.1 small.2.1 small.2.2 load low
    rw [← cap_eq]
    exact CarrierSlot.check matchRate ok 4 g radix i (cap ws i) fit
      ((Nat.mul_le_mul_right _ le).trans_eq (quoted_eq ws i small room))
  · have e : amount counts Entry.price (menu u 4 g) i = 0 := by
      apply List.sum_eq_zero
      intro _ hx
      obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hx
      exact if_neg (fun (eq : counts x = i) => small (eq ▸ menu_small ok g x mem))
    rw [e,zero_mul,← cap_eq]
    exact Nat.cast_nonneg _

#print axioms tested
end
end Uniform2754.CarrierSlot.Packed
