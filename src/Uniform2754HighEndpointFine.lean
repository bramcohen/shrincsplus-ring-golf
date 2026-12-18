import Uniform2754ChainRepairPhysicalPool
import Uniform2754HighEndpointRegroup
import Uniform2754HighEndpointTicks
/-! D1 endpoints with two groupings (danieljperry-c1).

`Forest.Physical.pool` lifts every late date j = 26..43 of a load to the same coarse endpoint
`dest`.  The stopped-carrier end review prices dates 27..32 (j = 26..31) on a finer grouping
(`fineEnd`: the actual load through 37 and from 54, else 40, 44, 49 or 53) and dates 33..36 on
`dest`.  `poolBy` accepts that split: the late part of each load is cut into j ∈ [26,32) and
j ∈ [32,44), the first lifted to `fineDest`, the second to `dest`.  The early part, gap invoice and
conclusion are those of `pool`.  Any endpoint map `D` with `q ≤ D k q + 1` on active loads works via
`liftBy`; the 2048/2045 step is `occurrenceStep`. -/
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

namespace Forest.Physical
open Direct

/-! ### Bills -/

def partBill (a b : ℕ) (p : ℕ → Fin 9 → ℚ) (gap : ℕ → ℚ) := ∑ j : Fin 44,
  if a ≤ j.val ∧ j.val < b then (∑ m, p j.val m) + (if j.val < 34 then gap j.val else 0) else 0

theorem partLe {k : Fin 3} {n a b : ℕ} {p : ℕ → Fin 9 → ℚ} {gap : ℕ → ℚ}
    (cover : ∀ j, a ≤ j → j < b → j < 44 → ∀ m, piece k n j m ≤ p j m)
    (short : ∀ j, a ≤ j → j < b → j < 34 → occurrenceCost (partialAt j 11) k n ≤ gap j) :
    afterIn a b k n ≤ partBill a b p gap := by
  refine sum_le_sum fun j _ => ?_
  split
  next h =>
    rw [partition]
    refine add_le_add (sum_le_sum fun m _ => cover _ h.1 h.2 j.isLt m) ?_
    split
    · exact short _ h.1 h.2 (by assumption)
    exact le_rfl
  exact le_rfl

def programBy (D₁ D₂ : Fin 3 → ℕ → ℕ) (G : Fin 3 → ℕ → ℕ) (p p₁ p₂ : Fin 3 → ℕ → ℕ → Fin 9 → ℚ)
    (last₁ last₂ : Fin 3 → ℕ → ℕ → ℚ) :=
  ∑ k : Fin 3, ∑ i ∈ range 98,
    ((if Active k (i+1) then startBill k (i+1) (p k (i+1)) + (G k (i+1):ℚ)/2^20 else 0) +
     (if AtBy D₁ k i then weightBy D₁ k i * partBill 26 32 (p₁ k (i+1)) (last₁ k (i+1)) else 0) +
     (if AtBy D₂ k i then weightBy D₂ k i * partBill 32 44 (p₂ k (i+1)) (last₂ k (i+1)) else 0))

theorem endBy {D : Fin 3 → ℕ → ℕ} (hD : Lifts D) {k : Fin 3} {a b : ℕ} (lo : 26 ≤ a) (e : ℕ)
    {p : ℕ → Fin 9 → ℚ} {gap : ℕ → ℚ}
    (cover : AtBy D k e → ∀ j, a ≤ j → j < b → j < 44 → ∀ m, piece k (e+1) j m ≤ p j m)
    (short : AtBy D k e → ∀ j, a ≤ j → j < b → j < 34 →
      occurrenceCost (partialAt j 11) k (e+1) ≤ gap j) :
    groupedBy D a b k e ≤ if AtBy D k e then weightBy D k e * partBill a b p gap else 0 := by
  by_cases hat : AtBy D k e
  · rw [if_pos hat]
    exact (liftBy hD k b lo e).trans
      (mul_le_mul_of_nonneg_left (partLe (cover hat) (short hat)) (weightBy_nonneg D k e))
  rw [if_neg hat, missingBy hat]


/-! ### The endpoint total

The prices come from the review's retained tick table, `EndTable.endPrice`, divided by the
endpoint weight, so the weight cancels and each row contributes its tick total.  `EndTable.rowPrice`
carries that cancellation for an arbitrary nonzero weight, so the two groupings share it. -/

/-- The fine end bill's prices: ticks over `2^20` and over the fine endpoint weight. -/
def endpointPriceFine (k : Fin 3) (n j : ℕ) (m : Fin 9) : ℚ :=
  EndTable.endPrice (weightBy fineDest k (n-1)) k.val n j m.val

/-- The coarse end bill's prices, at the Lean endpoint weight. -/
def endpointPrice (k : Fin 3) (n j : ℕ) (m : Fin 9) : ℚ :=
  EndTable.endPrice (weightBy HighSource.dest k (n-1)) k.val n j m.val

/-- One row of the fine bill is its tick total. -/
theorem fineRowTicks {k : Fin 3} {e : ℕ} (hw : weightBy fineDest k e ≠ 0) (j : ℕ) :
    weightBy fineDest k e * ∑ m : Fin 9, endpointPriceFine k (e+1) j m
      = (EndTable.rowTotal k.val (e+1) j : ℚ) / 2 ^ 20 := by
  simpa only [endpointPriceFine, Nat.add_sub_cancel] using EndTable.rowPrice hw k.val (e+1) j

/-- One row of the coarse bill is its tick total. -/
theorem coarseRowTicks {k : Fin 3} {e : ℕ} (hw : weightBy HighSource.dest k e ≠ 0) (j : ℕ) :
    weightBy HighSource.dest k e * ∑ m : Fin 9, endpointPrice k (e+1) j m
      = (EndTable.rowTotal k.val (e+1) j : ℚ) / 2 ^ 20 := by
  simpa only [endpointPrice, Nat.add_sub_cancel] using EndTable.rowPrice hw k.val (e+1) j

/-- `pool` with the late dates split: j ∈ [26,32) lifted by `D₁` and priced by `p₁`, `last₁`;
    j ∈ [32,44) lifted by `D₂` and priced by `p₂`, `last₂`.  Early part and gap as in `pool`.
    `D₁ = fineDest`, `D₂ = dest` is the end-review grouping; `fun _ q => q-1` prices per load. -/
theorem poolBy (D₁ D₂ : Fin 3 → ℕ → ℕ) (h₁ : Lifts D₁) (h₂ : Lifts D₂)
    (G : Fin 3 → ℕ → ℕ) (p p₁ p₂ : Fin 3 → ℕ → ℕ → Fin 9 → ℚ)
    (last₁ last₂ : Fin 3 → ℕ → ℕ → ℚ)
    (gap : ∀ k n,29 ≤ n → n ≤ 73 → Active k n → sharedInvoice k n (G k n))
    (start : ∀ k n,29 ≤ n → n ≤ 73 → Active k n →
      ∀ j,j<26 → ∀ m,piece k n j m ≤ p k n j m)
    (late₁ : ∀ k e, AtBy D₁ k e →
      ∀ j,26≤j → j<32 → ∀ m,piece k (e+1) j m ≤ p₁ k (e+1) j m)
    (short₁ : ∀ k e, AtBy D₁ k e →
      ∀ j,26≤j → j<32 → occurrenceCost (partialAt j 11) k (e+1) ≤ last₁ k (e+1) j)
    (late₂ : ∀ k e, AtBy D₂ k e →
      ∀ j,32≤j → j<44 → ∀ m,piece k (e+1) j m ≤ p₂ k (e+1) j m)
    (short₂ : ∀ k e, AtBy D₂ k e →
      ∀ j,32≤j → j<34 → occurrenceCost (partialAt j 11) k (e+1) ≤ last₂ k (e+1) j) :
    largeBill (during deepRate) ≤ programBy D₁ D₂ G p p₁ p₂ last₁ last₂ / 10^6 := by
  rw [le_div_iff₀ (by norm_num : (0:ℚ)<10^6), mul_comm, HighSource.billIdentity]
  refine sum_le_sum fun k _ => ?_
  rw [sum_add_distrib, groupedSplitBy h₁ h₂]
  simp only [sum_add_distrib]
  rw [add_assoc]
  refine add_le_add (sum_le_sum fun i hi => ?_) (add_le_add (sum_le_sum fun i _ => ?_)
    (sum_le_sum fun i _ => ?_))
  · by_cases a : Active k (i+1)
    · rw [if_pos a]
      have m := activeRange k ⟨i,mem_range.mp hi⟩ a
      refine (activeLine k i (mem_range.mp hi) a).trans (((gap k _ a.1 m a).paid a.1 m).trans ?_)
      exact add_le_add_left (startLe (start k _ a.1 m a)) _
    rw [if_neg a,HighSource.weighted,if_neg a]
  · exact endBy h₁ (le_refl 26) i
      (fun hat j l h _ m => late₁ k i hat j l h m) (fun hat j l h _ => short₁ k i hat j l h)
  · exact endBy h₂ (by norm_num) i
      (fun hat j l h _ m => late₂ k i hat j l h m) (fun hat j l _ s => short₂ k i hat j l s)

/-- Per-load pricing: no grouping. -/
theorem selfLifts : Lifts (fun _ q => q - 1) := by
  intro k q act
  have := activeSmall act
  -- beta-reduce the lift, or omega treats `(fun _ q => q - 1) k q` as an atom
  dsimp only
  omega



theorem atDest (k : Fin 3) (e : ℕ) : AtBy HighSource.dest k e ↔ AtEndpoint k e := Iff.rfl

/-- The end-review grouping, in the shape agreed with the highLoad assembly. -/
def programFine (G : Fin 3 → ℕ → ℕ) (p pF : Fin 3 → ℕ → ℕ → Fin 9 → ℚ)
    (last lastF : Fin 3 → ℕ → ℕ → ℚ) :=
  programBy fineDest HighSource.dest G p pF p lastF last

theorem poolFine (G : Fin 3 → ℕ → ℕ) (p pF : Fin 3 → ℕ → ℕ → Fin 9 → ℚ)
    (last lastF : Fin 3 → ℕ → ℕ → ℚ)
    (gap : ∀ k n,29 ≤ n → n ≤ 73 → Active k n → sharedInvoice k n (G k n))
    (start : ∀ k n,29 ≤ n → n ≤ 73 → Active k n →
      ∀ j,j<26 → ∀ m,piece k n j m ≤ p k n j m)
    (lateFine : ∀ k e, AtBy fineDest k e →
      ∀ j,26≤j → j<32 → ∀ m,piece k (e+1) j m ≤ pF k (e+1) j m)
    (shortFine : ∀ k e, AtBy fineDest k e →
      ∀ j,26≤j → j<32 → occurrenceCost (partialAt j 11) k (e+1) ≤ lastF k (e+1) j)
    (late : ∀ k e,AtEndpoint k e →
      ∀ j,32≤j → j<44 → ∀ m,piece k (e+1) j m ≤ p k (e+1) j m)
    (short : ∀ k e,AtEndpoint k e →
      ∀ j,32≤j → j<34 → occurrenceCost (partialAt j 11) k (e+1) ≤ last k (e+1) j) :
    largeBill (during deepRate) ≤ programFine G p pF last lastF / 10^6 :=
  poolBy fineDest HighSource.dest fineLifts destLifts G p pF p lastF last gap start
    lateFine shortFine (fun k e h => late k e ((atDest k e).mp h))
    (fun k e h => short k e ((atDest k e).mp h))

#print axioms poolBy
#print axioms poolFine
#print axioms weightDest
end Forest.Physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
