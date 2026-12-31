import Uniform2752TerminalFactors

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.RefinedGate
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

def unitCode (r : ℕ) : Factors → ℕ
  | [] => 1
  | f :: fs => (1 + f.1*r + f.2*r^7) * unitCode r fs

def fieldBase : ℕ := 2^18

def firstCode : ℕ → ℕ
  | 0 => 1
  | 1 => 1 + 8*fieldBase + 8*fieldBase^7
  | s+2 => (1 + (if s = 0 then 8 else if s = 1 then 4 else 2)*fieldBase +
      2*fieldBase^7) * firstCode (s+1)

def pairCode (s : ℕ) (h : Bool) :=
  if h && decide (2 ≤ s) then (1 + 4*fieldBase^7) * firstCode (s-1)
  else firstCode s

def pairFactors (s : ℕ) (h : Bool) :=
  peakFactors s (min (if h then 2 else 1) s)

theorem unit_eval (r : ℕ) (fs : Factors) :
    (weighted 6 1 fs).eval r = unitCode r fs := by
  induction fs with
  | nil => simp [weighted, unitCode]
  | cons f fs ih =>
    simp [weighted, unitCode, twoRates, ih]

theorem field_read (R z i : ℕ) :
    _root_.Alias29.Radix.unpack R z i = z / R^i % R := by
  induction i generalizing z with
  | zero => simp [_root_.Alias29.Radix.unpack]
  | succ i ih =>
    rw [_root_.Alias29.Radix.unpack, ih, Nat.div_div_eq_div_mul, pow_succ']

theorem pair_data : ∀ s : Fin 7, ∀ h : Bool,
    unitCode 1 (pairFactors s.val h) < fieldBase ∧
    unitCode fieldBase (pairFactors s.val h) = pairCode s.val h := by
  decide +kernel

theorem pair_read (s : ℕ) (h : Bool) (hs : s ≤ 6) (e l : ℕ) (he : e ≤ 6) :
    pairCode s h / fieldBase^(e+7*l) % fieldBase =
      triangle (pairFactors s h) e l := by
  obtain ⟨hm, hc⟩ := pair_data ⟨s, Nat.lt_succ_of_le hs⟩ h
  have fit : (pairFactors s h).length ≤ 6 := by
    unfold pairFactors
    rw [peakFactors_length _ _ (min_le_right _ _)]
    exact hs
  have big : (weighted 6 1 (pairFactors s h)).eval 1 < fieldBase := by
    rw [unit_eval]
    exact hm
  have hr := readEval _ _ (e+7*l) big
  change unitCode fieldBase (pairFactors s h) = pairCode s h at hc
  rw [field_read, unit_eval, hc, weighted_coeff 6 1 _ fit e l he, one_pow, one_mul] at hr
  exact hr

#print axioms unit_eval
#print axioms field_read
#print axioms pair_data
#print axioms pair_read

end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.RefinedGate
