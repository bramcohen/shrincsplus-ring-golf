import Uniform2754OrderedRankPolynomial
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

namespace Coins.Account.WordPrice
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {n : ℕ} (j : Fin 11) (Y : Fin n → Run)


open Colors CarrierFinite

open Rolling CarrierAccept
variable {g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census}
    {σ : CarrierAccept.Shape} {t : Colors.Strip}


variable (F : Run → ℚ) (c : Bool)

def term (D : ℕ → ℚ) (L : List Run) :=
  (L.map F).prod * D (L.map survival).sum

def weightsAt (b : ℕ) := ∑ r∈pool c,if survival r=b then F r else 0

def advance (D : ℕ → ℚ) (i : ℕ) :=
  weightsAt F c 0 * D i + weightsAt F c 1 * D (1+i)

theorem splitWeights (D : ℕ → ℚ) (i : ℕ) :
    advance F c D i = ∑ r∈pool c,F r * D (survival r+i) := by
  rw [advance,weightsAt,weightsAt,sum_mul,sum_mul,←sum_add_distrib]
  apply sum_congr rfl
  intro r _
  unfold survival takeBit
  split <;> simp

theorem wordsStep (D : ℕ → ℚ) (k : ℕ) :
    ∑ L∈words c (k+1),term F D L =
      ∑ L∈words c k,term F (advance F c D) L := by
  rw [words,sum_image]
  · rw [sum_product,sum_comm]
    apply sum_congr rfl
    intro L _
    rw [term,splitWeights,mul_sum]
    apply sum_congr rfl
    intro r _
    simp only [term,List.map_cons,List.prod_cons,List.sum_cons]
    ring
  intro a _ b _ eq
  exact Prod.ext (List.cons.inj eq).1 (List.cons.inj eq).2

def evolve : ℕ → (ℕ → ℚ) → ℕ → ℚ
  | 0,D => D
  | k+1,D => evolve k (advance F c D)

theorem wordsSum (D : ℕ → ℚ) (k : ℕ) :
    ∑ L∈words c k,term F D L = evolve F c k D 0 := by
  induction k generalizing D with
  | zero => simp [words,term,evolve]
  | succ k ih => rw [wordsStep,evolve,ih]

#print axioms wordsSum
end Coins.Account.WordPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
