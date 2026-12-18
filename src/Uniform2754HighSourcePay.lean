import Uniform2754HighSourcePartition

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Batch Finset Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def retain (A K : Occurrence) : Occurrence := fun k n a x => A k n a x ∧ K k n a x
def discard (A K : Occurrence) : Occurrence := fun k n a x => A k n a x ∧ ¬K k n a x

theorem retainedCost (k : Fin 3) (n i h : ℕ) (K : Occurrence) :
    occurrenceCost (deepAt i) k n =
      occurrenceCost (retain (whole i h) K) k n +
      occurrenceCost (retain (partialAt i h) K) k n +
      occurrenceCost (discard (deepAt i) K) k n := by
  unfold occurrenceCost
  rw [←avgPlus,←avgPlus]
  apply congrArg avg
  funext b
  rw [←mul_add,←mul_add,←avgPlus,←avgPlus]
  apply congrArg (fun y => Load.unitCap k * avg y)
  funext y
  by_cases g : K k n b y <;> by_cases e : completeAt k b y i h <;>
    simp [Masks.ind,retain,discard,whole,partialAt,e,g]

variable (k : Fin 3) (n : ℕ)
def firstPart (f : ℕ → ℚ) := ∑ j : Fin 44, if j.val < 26 then f j.val else 0
def lastPart (f : ℕ → ℚ) := ∑ j : Fin 44, if j.val < 26 then 0 else f j.val
def commonPrice := (10:ℚ)^6 * npos k * Load.common k.val n
def localBill (A : ℕ → Occurrence) := firstPart (fun j => occurrenceCost (A j) k n)

theorem localSplit (height : ℕ → ℕ) (K : ℕ → Occurrence) :
    before k n =
      localBill k n (fun j => retain (whole j (height j)) (K j)) +
      localBill k n (fun j => retain (partialAt j (height j)) (K j)) +
      localBill k n (fun j => discard (deepAt j) (K j)) := by
  unfold before localBill firstPart
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  split
  · exact retainedCost _ _ _ _ _
  simp

def earlyPrice (A : ℕ → Occurrence) := commonPrice k n * localBill k n A

def payEarly (active : Active k n) (height : ℕ → ℕ) (K : ℕ → Occurrence)
    (extra : ℚ)
    (complete : earlyPrice k n (fun j => retain (whole j (height j)) (K j)) ≤
      (allocation k.val n).complete/(2:ℚ)^20)
    (gap : earlyPrice k n (fun j => retain (partialAt j (height j)) (K j)) ≤
      (allocation k.val n).gap/(2:ℚ)^20)
    (prune : earlyPrice k n (fun j => discard (deepAt j) (K j)) ≤
      (allocation k.val n).prune/(2:ℚ)^20 + extra) : EarlyQuote k n extra := by
  refine ⟨_,_,(allocation k.val n).prune/(2:ℚ)^20,?_,complete,gap,le_rfl⟩
  rw [weighted,if_pos active,localSplit k n height K,mul_add,mul_add]
  unfold earlyPrice commonPrice at *
  linarith only [prune]

theorem payLate (e : ℕ) (rate : ℕ → ℚ)
    (cost : ∀ j, 26≤j → j<44 → occurrenceCost (deepAt j) k (e+1) ≤ rate j)
    (limit : endpointWeight k e * lastPart rate ≤
      (allocation k.val (e+1)).late/(2:ℚ)^20) : EndpointQuote k e := by
  refine le_trans ?_ limit
  have pos : 0≤endpointWeight k e := by
    unfold endpointWeight
    apply sum_nonneg
    intro j _
    split
    · unfold Load.common;positivity
    exact le_rfl
  apply mul_le_mul_of_nonneg_left _ pos
  apply sum_le_sum
  intro j _
  split
  · exact le_rfl
  exact cost _ (by omega) j.isLt
#print axioms payEarly
#print axioms payLate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
