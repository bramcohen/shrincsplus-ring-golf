import Uniform2754HighSourceTable
import Alias29Balance

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Finset Contacts Batch
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000

/-- These are the actual prices in the D1 bill. Occurrence cost includes
    the ticket factor, leaving only the common bank, position and unit factors. -/
def weighted (x : RawRates) (k : Fin 3) (q : ℕ) :=
  if 28<q ∧ q<edgeCut k then
    (10:ℚ)^6 * npos k * Load.common k.val q * x k q else 0

def before (k : Fin 3) (q : ℕ) := ∑ j : Fin 44,
  if j.val < 26 then occurrenceCost (deepAt j.val) k q else 0
def after (k : Fin 3) (q : ℕ) := ∑ j : Fin 44,
  if j.val < 26 then 0 else occurrenceCost (deepAt j.val) k q

theorem splitRow (k : Fin 3) (q : ℕ) :
    deepRate k q = before k q + after k q := by
  unfold deepRate before after
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  split <;> simp

def dest (k : Fin 3) (q : ℕ) :=
  min 97 ((allocation k.val q).endpoint - 1)
def grouped (k : Fin 3) (e : ℕ) :=
  ∑ i ∈ range 98, if dest k (i+1)=e then weighted after k (i+1) else 0

theorem regroup (k : Fin 3) :
    ∑ e ∈ range 98, grouped k e = ∑ i ∈ range 98, weighted after k (i+1) := by
  unfold grouped
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have hd : dest k (i+1) ∈ range 98 := by unfold dest; simp only [mem_range]; omega
  simp [hd]

theorem billIdentity :
    (10:ℚ)^6 * largeBill (during deepRate) =
    ∑ k : Fin 3, ∑ i ∈ range 98, (weighted before k (i+1) + grouped k i) := by
  unfold largeBill Load.unscaled
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  rw [sum_add_distrib,regroup,←sum_add_distrib,mul_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [weighted,during,splitRow]
  split_ifs <;> first | omega | ring

/-- An early witness contains one source omission and one correction allocation
    for the entire physical load, independently of which suffix wins each cell. -/
structure EarlyQuote (k : Fin 3) (q : ℕ) (extra : ℚ) where
  complete : ℚ
  gap : ℚ
  omitted : ℚ
  cover : weighted before k q ≤ complete + gap + omitted + extra
  fullOK : complete ≤ (allocation k.val q).complete / (2:ℚ)^20
  gapOK : gap ≤ (allocation k.val q).gap / (2:ℚ)^20
  skipOK : omitted ≤ (allocation k.val q).prune / (2:ℚ)^20

theorem earlyBound {k : Fin 3} {q : ℕ} {extra : ℚ} (p : EarlyQuote k q extra) :
    weighted before k q ≤ earlyTicks k.val q / (2:ℚ)^20 + extra := by
  refine p.cover.trans ?_
  unfold earlyTicks
  push_cast
  linarith only [p.fullOK,p.gapOK,p.skipOK]

def LateBound (k : Fin 3) (e : ℕ) :=
  grouped k e ≤ (allocation k.val (e+1)).late / (2:ℚ)^20

theorem baseline (extra : Fin 3 → ℕ → ℚ)
    (early : ∀ k i, i < 98 → EarlyQuote k (i+1) (extra k i))
    (late : ∀ k e, e < 98 → LateBound k e)
    (corr : (∑ k : Fin 3, ∑ i ∈ range 98, extra k i) ≤ correction) :
    largeBill (during deepRate) ≤ 1531/10^6 := by
  rw [le_div_iff₀ (by norm_num : (0:ℚ)<10^6),mul_comm,billIdentity]
  refine le_trans ?_ price
  refine le_trans ?_ (add_le_add_right corr ((allTicks:ℚ)/2^20))
  unfold allTicks
  push_cast
  simp only [sum_div,←sum_add_distrib]
  apply sum_le_sum
  intro k _
  apply sum_le_sum
  intro i hi
  have e := earlyBound (early k i (mem_range.mp hi))
  have l := late k i (mem_range.mp hi)
  unfold LateBound at l
  linarith only [e,l]
#print axioms billIdentity
#print axioms baseline
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
