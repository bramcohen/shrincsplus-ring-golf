import Mathlib.Tactic.Eval
import Uniform2754HighSourceEncodedSparseBook
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option maxHeartbeats 24000000
set_option maxRecDepth 30000
section
private def endpoints (top : Bool) : Ledger :=
  sparseReceipt.mapIdx fun c row => row.mapIdx fun h u =>
    if c == 1 && h == 0 then (if top then 272861 else 3071728980000000)
    else (if top then u else 2^128) / Nat.gcd u (2^128)

def endpointNums : Ledger := eval% endpoints true
def endpointDens : Ledger := eval% endpoints false
end

def endpointNum (c h : ℕ) : ℕ := get (lookup endpointNums c) h
def endpointDen (c h : ℕ) : ℕ := get (lookup endpointDens c) h
def endpoint (c h : ℕ) : ℚ := (endpointNum c h : ℚ) / endpointDen c h

/-- The last two inequalities characterize the upward rounding uniquely,
including when the ledger entry is zero. -/
def outward (a b u : ℕ) : Prop :=
  0 < b ∧ a * 2^128 ≤ u * b ∧ u * b < a * 2^128 + b

instance (a b u : ℕ) : Decidable (outward a b u) := by unfold outward; infer_instance

def rowTest : ℕ → List ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _ => true
  | m+1, a::as, b::bs, u::us => decide (outward a b u) && rowTest m as bs us
  | _+1, _, _, _ => false

theorem rowSound {m : ℕ} {as bs us : List ℕ} (p : rowTest m as bs us = true)
    (h : ℕ) (hm : h < m) : outward (get as h) (get bs h) (get us h) := by
  induction m generalizing as bs us h with
  | zero => omega
  | succ m ih =>
    cases as with
    | nil => simp [rowTest] at p
    | cons a as =>
      cases bs with
      | nil => simp [rowTest] at p
      | cons b bs =>
        cases us with
        | nil => simp [rowTest] at p
        | cons u us =>
          simp only [rowTest, Bool.and_eq_true, decide_eq_true_eq] at p
          cases h with
          | zero => exact p.1
          | succ h => exact ih p.2 h (by omega)

def roundingTest : Bool :=
  (List.range 79).all fun c =>
    rowTest (79-c) (lookup endpointNums c) (lookup endpointDens c) (lookup sparseReceipt c)

theorem roundingChecked : roundingTest = true := by decide +kernel

theorem endpoint_rounding (c h : ℕ) (hc : c+h ≤ 78) :
    outward (endpointNum c h) (endpointDen c h) (get (lookup sparseReceipt c) h) := by
  have chk := roundingChecked
  unfold roundingTest at chk
  exact rowSound (List.all_eq_true.mp chk c (List.mem_range.mpr (by omega))) h (by omega)

theorem endpoint_le (c h : ℕ) (hc : c+h ≤ 78) :
    endpoint c h ≤ limit sparseReceipt c h := by
  obtain ⟨hb, hu, _⟩ := endpoint_rounding c h hc
  unfold endpoint limit
  rw [div_le_div_iff₀ (by exact_mod_cast hb) (by positivity)]
  exact_mod_cast hu

theorem fromEndpoint (c h : ℕ) (hc : c+h ≤ 78) (n : ℤ) (d : ℕ)
    (hd : 0 < d) (hn : n * endpointDen c h ≤ (endpointNum c h : ℤ) * d) :
    (n : ℚ) / d ≤ limit sparseReceipt c h := by
  apply le_trans _ (endpoint_le c h hc)
  have hb := (endpoint_rounding c h hc).1
  unfold endpoint
  rw [div_le_div_iff₀ (by exact_mod_cast hd) (by exact_mod_cast hb)]
  exact_mod_cast hn

#print axioms roundingChecked
#print axioms endpoint_rounding
#print axioms endpoint_le
#print axioms fromEndpoint
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
