import Uniform2754HighSourceEndpoint
/-! D1 endpoint regrouping, independent of the gap ledger (danieljperry-c1).

Split out of `Uniform2754HighEndpointFine.lean` so that it checks against
`Uniform2754HighSourceEndpoint` alone: the pool assembly needs
`Uniform2754ChainRepairPhysicalPool`, whose closure contains table modules that need more
memory than some hosts have.  Everything here is the endpoint regrouping itself. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000

namespace Forest.Physical

/-- The late rate of a load restricted to dates j ∈ [a,b). -/
def afterIn (a b : ℕ) (k : Fin 3) (q : ℕ) : ℚ := ∑ j : Fin 44,
  if a ≤ j.val ∧ j.val < b then occurrenceCost (deepAt j.val) k q else 0

theorem afterSplit (k : Fin 3) (q : ℕ) :
    HighSource.after k q = afterIn 26 32 k q + afterIn 32 44 k q := by
  unfold HighSource.after afterIn
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have := j.isLt
  by_cases h1 : j.val < 26
  · simp [h1, show ¬ 26 ≤ j.val by omega, show ¬ 32 ≤ j.val by omega]
  by_cases h2 : j.val < 32
  · simp [h1, h2, show 26 ≤ j.val by omega, show ¬ 32 ≤ j.val by omega]
  simp [h1, h2, show 32 ≤ j.val by omega, show 26 ≤ j.val by omega, this]

theorem inStep (k : Fin 3) {a : ℕ} (b n : ℕ) (lo : 26 ≤ a) :
    afterIn a b k n ≤ 2048/2045 * afterIn a b k (n+1) := by
  rw [afterIn, afterIn, mul_sum]
  refine sum_le_sum fun j _ => ?_
  split
  next h => exact HighSource.occurrenceStep k n j.val (by omega)
  simp

theorem inLift (k : Fin 3) {a : ℕ} (b : ℕ) (lo : 26 ≤ a) {n e : ℕ} (h : n ≤ e) :
    afterIn a b k n ≤ (2048/2045:ℚ)^(e-n) * afterIn a b k e := by
  induction e, h using Nat.le_induction with
  | base => simp
  | succ e h ih =>
    refine ih.trans ?_
    rw [show e+1-n = e-n+1 by omega, pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (inStep k b e lo) (by positivity)

/-! ### Grouping by an arbitrary endpoint map -/

/-- A load q of width k is lifted to load `D k q + 1`. -/
def Lifts (D : Fin 3 → ℕ → ℕ) := ∀ k q, Active k q → q ≤ D k q + 1 ∧ D k q < 98

def groupedBy (D : Fin 3 → ℕ → ℕ) (a b : ℕ) (k : Fin 3) (e : ℕ) :=
  ∑ i ∈ range 98, if D k (i+1) = e then HighSource.weighted (afterIn a b) k (i+1) else 0

def weightBy (D : Fin 3 → ℕ → ℕ) (k : Fin 3) (e : ℕ) :=
  ∑ i ∈ range 98, if D k (i+1) = e ∧ Active k (i+1) then
      (10:ℚ)^6 * npos k * Load.common k.val (i+1) * (2048/2045:ℚ)^(e-i) else 0

def AtBy (D : Fin 3 → ℕ → ℕ) (k : Fin 3) (e : ℕ) := ∃ i < 98, Active k (i+1) ∧ D k (i+1) = e

theorem weightBy_nonneg (D : Fin 3 → ℕ → ℕ) (k : Fin 3) (e : ℕ) : 0 ≤ weightBy D k e := by
  unfold weightBy
  refine sum_nonneg fun i _ => ?_
  split
  · unfold Load.common; positivity
  exact le_rfl

theorem liftBy {D : Fin 3 → ℕ → ℕ} (hD : Lifts D) (k : Fin 3) {a : ℕ} (b : ℕ) (lo : 26 ≤ a)
    (e : ℕ) : groupedBy D a b k e ≤ weightBy D k e * afterIn a b k (e+1) := by
  rw [groupedBy, weightBy, sum_mul]
  refine sum_le_sum fun i _ => ?_
  by_cases t : D k (i+1) = e
  · by_cases act : Active k (i+1)
    · rw [if_pos t, HighSource.weighted, if_pos act, if_pos (And.intro t act),
        mul_assoc _ _ (afterIn a b k (e+1))]
      apply mul_le_mul_of_nonneg_left _ (by unfold Load.common; positivity)
      have g := inLift k b lo (n:=i+1) (e:=e+1) (by have := (hD k _ act).1; omega)
      simpa only [Nat.add_sub_add_right] using g
    rw [if_pos t, HighSource.weighted, if_neg act, if_neg (fun x => act x.2), zero_mul]
  rw [if_neg t, if_neg (fun x => t x.1), zero_mul]

theorem missingBy {D : Fin 3 → ℕ → ℕ} {a b : ℕ} {k : Fin 3} {e : ℕ} (h : ¬ AtBy D k e) :
    groupedBy D a b k e = 0 := by
  refine sum_eq_zero fun i hi => ?_
  by_cases m : D k (i+1) = e
  · have act : ¬ Active k (i+1) := fun r => h ⟨i, mem_range.mp hi, r, m⟩
    simp only [if_pos m, HighSource.weighted, if_neg act]
  exact if_neg m

theorem regroupBy {D : Fin 3 → ℕ → ℕ} (hD : Lifts D) (a b : ℕ) (k : Fin 3) :
    ∑ e ∈ range 98, groupedBy D a b k e =
      ∑ i ∈ range 98, HighSource.weighted (afterIn a b) k (i+1) := by
  unfold groupedBy
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases act : Active k (i+1)
  · rw [sum_ite_eq]
    rw [if_pos (mem_range.mpr (hD k _ act).2)]
  have z : HighSource.weighted (afterIn a b) k (i+1) = 0 := by
    simp only [HighSource.weighted, if_neg act]
  simp only [z, ite_self, sum_const_zero]

/-! ### The two maps used by the end review -/

def fineEnd (q : ℕ) : ℕ :=
  if q ≤ 37 ∨ 54 ≤ q then q else if q ≤ 40 then 40 else if q ≤ 44 then 44 else
    if q ≤ 49 then 49 else 53

def fineDest (_k : Fin 3) (q : ℕ) : ℕ := min 97 (fineEnd q - 1)

theorem activeSmall {k : Fin 3} {q : ℕ} (h : Active k q) : 29 ≤ q ∧ q ≤ 73 := by
  obtain ⟨l, r⟩ := h
  have c : _root_.Short2755.Primary.RootGame.Alias29.Reentry.edgeCut k ≤ 74 := by
    fin_cases k <;> decide
  omega

theorem fineLifts : Lifts fineDest := by
  intro k q act
  have := activeSmall act
  unfold fineDest fineEnd
  split_ifs <;> omega

theorem destLifts : Lifts HighSource.dest := by
  intro k q act
  have r := activeSmall act
  have g := HighSource.tierCheck k ⟨q-1, by omega⟩ (by rwa [show q-1+1 = q by omega])
  simp only [show q-1+1 = q by omega] at g
  unfold HighSource.dest
  omega

theorem weightDest (k : Fin 3) (e : ℕ) : weightBy HighSource.dest k e = HighSource.endpointWeight k e := rfl

theorem groupedSplitBy {D₁ D₂ : Fin 3 → ℕ → ℕ} (h₁ : Lifts D₁) (h₂ : Lifts D₂) (k : Fin 3) :
    ∑ e ∈ range 98, HighSource.grouped k e =
      ∑ e ∈ range 98, (groupedBy D₁ 26 32 k e + groupedBy D₂ 32 44 k e) := by
  rw [HighSource.regroup, sum_add_distrib, regroupBy h₁, regroupBy h₂, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [HighSource.weighted]
  split_ifs
  · rw [afterSplit]; ring
  · simp

#print axioms groupedSplitBy
#print axioms regroupBy
#print axioms fineLifts
#print axioms destLifts
#print axioms weightDest
end Forest.Physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
