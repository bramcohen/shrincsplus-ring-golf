import Uniform2754ChainRepairPass
import Uniform2754ChainRepairCensus
import Uniform2754ChainRepairNested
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
variable {q z : ℕ} {S : Fin n → Finset Seed} {t : Tape} {c : Roles n}

def charges (B : ℕ) (T : Finset (Fin n)) (t : Tape) (f : EndQuote n) :=
  ∀ D j, ∃ W : ↥T → Bool → ℚ,
    (∀ i, Flex.Input play (goal B t) (selectedSeeds (goal B t) D T j i) (orient T j i) (W i)) ∧
    singlePay D T j W ≤ f D j

theorem linked (h : B≤44) {f : EndQuote n} (u : charges B c.T t f) :
    avg (fun v => pass28 q z B v t c S) ≤ avg (fun v => both q z B v t c S f) := by
  rw [averageEarlier c.T]
  apply avgMono; intro v
  let m := fun (R : Paired.Ranks ↥c.T) D j => renewCount B D c.T j (switchRanks c.T v R) t
  have e (R : Paired.Ranks ↥c.T) :
      pass28 q z B (switchRanks c.T v R) t c S=both q z B v t c S (m R) :=
    bothSwitch R q z B v t c S (m R)
  simp_rw [e]
  rw [bothAverage m]
  apply bothMono
  intro D j
  obtain ⟨W,d,g⟩ := u D j
  exact (forcedMean (v:=v) h d).trans g

def priced (q z n B : ℕ) (C : ℕ → ℚ) :=
  ∀ U : Finset (Fin n),∀ R : Finset (Roles n),(∀ c∈R,c.support=U) →
    ∃ f : Roles n → Tape → EndQuote n,
      (∀ c∈R,∀ t,charges B c.T t (f c t)) ∧
      (∑ c∈R,avg (fun t => avg (fun v => both q z B v t c (pool B U) (f c t))) *
        c.fee q z B)/(2^46:ℚ)^n ≤ C U.card * U.card.factorial

theorem pricedCeiling {C : ℕ → ℚ} (l : B=28 ∨ B=32) (p : priced q z n B C) :
    Plan.repairedCeiling q z n k B C := by
  apply stagedCeiling l
  intro U R m
  obtain ⟨f,h,z0⟩ := p U R m
  refine le_trans ?_ z0
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun c h' => mul_le_mul_of_nonneg_right ?_ (c.nonneg _ _ _)
  rw [avgSwap]
  exact avgMono fun t => linked (by omega) (h c h' t)
#print axioms pricedCeiling
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

