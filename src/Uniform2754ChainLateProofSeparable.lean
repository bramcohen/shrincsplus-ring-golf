import Uniform2754ChainLateProofConvolution
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

set_option maxRecDepth 12000
variable {B D : Type} [Fintype B] [DecidableEq B]

def expansion (S : Finset D) (c : D → ℚ) (F : D → B → ℚ) (h : B → ℕ) :=
  ∑ d ∈ S, c d * ∏ b, F d b ^ h b

theorem tensorEvaluate (w : B → ℚ) (S : Finset D) (c : D → ℚ)
    (F : D → B → ℚ) (n : ℕ) :
    convolution w (expansion S c F) n 0 =
      ∑ d ∈ S, c d * (∑ b, w b * F d b)^n := by
  rw [← allLabelsSum]
  simp only [Pi.zero_apply,zero_add,expansion,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  have e : (∑ g : Fin n → B, ∏ i, w (g i) * F d (g i)) = (∑ b, w b * F d b)^n := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) v => w v * F d v)]
    simp
  rw [← e,mul_sum]
  apply sum_congr rfl
  intro g _
  rw [← typeProduct g (F d),prod_mul_distrib]
  ring

theorem tensorUpper (w : B → ℚ) (P : (B → ℕ) → ℚ) (S : Finset D)
    (c : D → ℚ) (F : D → B → ℚ) (nn : ∀ b, 0 ≤ w b)
    (upper : ∀ g : Fin n → B, (∀ i, 0 < w (g i)) →
       P (freq g) ≤ expansion S c F (freq g)) :
    convolution w P n 0 ≤ ∑ d ∈ S, c d * (∑ b, w b * F d b)^n := by
  rw [← tensorEvaluate,← allLabelsSum,← allLabelsSum]
  simp only [Pi.zero_apply,zero_add]
  apply sum_le_sum
  intro g _
  by_cases live : ∀ i, 0 < w (g i)
  · exact mul_le_mul_of_nonneg_right (upper g live) (prod_nonneg fun i _ => nn (g i))
  push Not at live
  obtain ⟨i,h⟩ := live
  rw [prod_eq_zero (mem_univ i) (le_antisymm h (nn (g i))),mul_zero,mul_zero]

local instance : DecidableEq TraceLabel := Classical.typeDecidableEq _

theorem tensorCensus (k : Fin 3) (hn : 0<n) (hj : j<44) (p : Profile)
    (S : Ticket → Finset D) (c : Ticket → D → ℚ) (F : Ticket → D → Label k j → ℚ)
    (upper : ∀ x, ∀ g : Fin n → Label k j, (∀ i, 0 < routeRate x (g i)) →
      groupPrice n p (freq g) ≤ expansion (S x) (c x) (F x) (freq g)) :
    census k hn hj p ≤ Load.unitCap k * avg (fun x =>
      ∑ d ∈ S x, c x d * (∑ b, routeRate x b * F x d b)^n) := by
  refine le_trans (convolutionCensus k hn hj p) ?_
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  apply avgMono
  intro x
  refine tensorUpper _ _ _ _ _ ?_ (upper x)
  intro b
  rw [← rateExact x b hj,countRate]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

#print axioms tensorCensus
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
