import Uniform2754ChainRepairLoop
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
theorem avgBudget {I V T : Type} [Fintype V] [Fintype T] (R : Finset I) (D : ℚ)
    (fee : I → ℚ) (F : V → T → I → ℚ) :
    avg (fun v => avg (fun t => (∑ i∈R,F v t i * fee i)/D)) =
      (∑ i∈R,avg (fun v => avg (fun t => F v t i)) * fee i)/D := by
  have scale {A : Type} [Fintype A] (f : A → ℚ) (d : ℚ) :
      avg (fun a => f a * d) = avg f * d := by rw [avg,avg,←sum_mul];ring
  have e (v : V) := avgLinear R (fun i t => F v t i * fee i)
  have p := avgLinear R (fun i v => avg (fun t => F v t i) * fee i)
  simp only [scale] at e p
  simp only [div_eq_mul_inv,scale,e,p]

def staged (q z n B : ℕ) (C : ℕ → ℚ) :=
  ∀ U : Finset (Fin n),∀ R : Finset (Roles n),(∀ c∈R,c.support=U) →
    (∑ c∈R,avg (fun v => avg (fun t => pass28 q z B v t c (pool B U))) * c.fee q z B)/(2^46:ℚ)^n
      ≤ C U.card * U.card.factorial

theorem stagedCeiling {q z : ℕ} {C : ℕ → ℚ} (l : B=28 ∨ B=32) (h : staged q z n B C) :
    Plan.repairedCeiling q z n k B C := by
  apply roleCeiling l
  intro U R m
  rw [avgBudget R _ (fun c => c.fee q z B)
    (fun v t c => ((batches q z B U v t c).card:ℚ))]
  refine le_trans ?_ (h U R m)
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_right ?_ (c.nonneg _ _ _)
  rw [renewTests q z B U c (by omega)]
  exact avgMono fun v => avgMono fun t => price28 (by omega) _ _ v t c _
#print axioms stagedCeiling
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

