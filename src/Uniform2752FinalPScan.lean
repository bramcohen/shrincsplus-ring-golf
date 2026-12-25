import Uniform2754FinalScan
import Uniform2754FinalPDraw
import Uniform2752FinalPInterval

/-! Statement and proofs; built by the lead before landing.

Scan-point-parametric retry scan for the digest key, in namespace `Scan2754P`. Stated:
the definitions `next`, `scan`, `prob`, `tries` (they depend on the scan point `P` only);
`advance` (`1/120000 <= freq P (data h)` and the odds-minus-lower-frequency bound by `freq * tilt`),
`step` (one-step recurrence for `1 - allowance`), `lower` (`1 - allowance n r <= prob n s k`),
and `once : 1 - tries <= 1/2^272` at `P`.

The scan point `P` and the upper end `H` of the scan interval are PARAMETERS: every estimate
assumes `hK : InScanH H P` (`Klo <= P.K <= H`, from `Uniform2752FinalPInterval`) and uses it only
through `acc_ge`/`a0`. Nothing mentions the constant `5713`; the `K = 5713` instance is the corollary
`once_5713` in this file.

Hypotheses remaining: only `InScanH H P`; no endpoint check is used in this module, so no `Ends H`
is needed and nothing is assumed from CandidateObligations.

Literals that are NOT functions of `K`: `614407`, `4992`, `2826625351680`, `145`, `512`, `120000`
(and `29`, `36`, `12`, `6`) are the old digest-scan key literals, kept as they are.

Joint satisfiability: the hypothesis `InScanH 5713 P` is inhabited by any scan point `P` with
`4379 <= P.K <= 5713`, and the remaining hypotheses (`usable f`, the carry `t`) are those of the
fixed-point scan, so the statements are not vacuous. -/

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Ticket Place)
open CellChoice.Build
open KeyTail
open _root_.Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754 (Cache allowance)
open _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P (acc_pos)
open _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (InScanH a0 acc_ge)
open _root_.Uniform2754.Calls.DigestP (acceptance)

variable (P : _root_.Alias29.U2754.DigestP.Point) {H : ℕ} {f : Failures} (h : usable f)
  (t : _root_.Alias29.U2754.DigestP.Carry P)

/-! The definitions `next`, `scan`, `prob`, `tries` depend on `P` only; the interval
hypothesis `InScanH H P` is used only in the estimates `advance`, `step`, `lower`, `once`. -/

def next (s : Cache) (k : ℕ) (x : Answer) : Cache × ℕ :=
  let p := (Draw2754P.read P x).1
  if p.2.2 ∈ s.2 ∨ p.2.2.2 ∈ f.top \ s.1 then (s,k+1)
  else if miss P h t x then
    ((s.1,if p ∈ f.leaf ∨ p.2 ∈ f.branch then s.2 else insert p.2.2 s.2),k)
  else if Draw2754P.check P Search.bare t x && decide (p.2.2.2 ∈ s.1) then
    ((s.1.erase p.2.2.2,s.2),k)
  else (s,k+1)

def scan (g : Answer → ℚ) : ℕ → Cache → ℕ → ℚ
  | 0,_,_ => 0
  | _+1,_,0 => 0
  | n+1,s,k+1 => umean Answer fun x =>
      (if good P (data h) t x then g x else 0) +
      (if good P (data h) t x then 0 else
        scan g n (next P h t s k x).1 (next P h t s k x).2)
def prob := scan P h t (fun _ => 1)

theorem advance (hK : InScanH H P) : 1/120000 ≤ freq P (data h) ∧
    _root_.Alias29.U2754.DigestP.odds P Search.bare - freq P (lowerData h) ≤ freq P (data h) * tilt := by
  have hA : a0 ≤ acceptance P := acc_ge P hK
  have hA0 : 0 ≤ acceptance P := (acc_pos P).le
  have c1 : (1:ℚ)/120000 ≤ a0 * (29*(Second.Zw:ℚ)/(29*(Z:ℚ))) := by decide +kernel
  have c2 : (1:ℚ) - ((29*2826625351680 - (614407+512*145)*(29*36) -
      12*(512*(29*4992*6)) : ℕ) : ℚ)/(29*(Z:ℚ)) ≤
      (29*(Second.Zw:ℚ)/(29*(Z:ℚ))) * tilt := by decide +kernel
  have lz : (0:ℚ) ≤ 29*(Second.Zw:ℚ)/(29*(Z:ℚ)) := by decide +kernel
  have hf : acceptance P * (29*(Second.Zw:ℚ)/(29*(Z:ℚ))) ≤ freq P (data h) := by
    unfold freq
    rw [barePrice P]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (limits (data h)).1 (by decide +kernel)) hA0
  have min : 1/120000 ≤ freq P (data h) :=
    c1.trans ((mul_le_mul_of_nonneg_right hA lz).trans hf)
  refine ⟨min,?_⟩
  have hl : _root_.Alias29.U2754.DigestP.odds P Search.bare - freq P (lowerData h) ≤
      acceptance P * (1 - ((29*2826625351680 - (614407+512*145)*(29*36) -
        12*(512*(29*4992*6)) : ℕ) : ℚ)/(29*(Z:ℚ))) := by
    unfold freq
    rw [barePrice P]
    have e := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Nat.cast_le (α:=ℚ) |>.mpr (lower_size h))
        (by decide +kernel : (0:ℚ) ≤ 29*(Z:ℚ))) hA0
    calc _ ≤ acceptance P - acceptance P * (((29*2826625351680 - (614407+512*145)*(29*36) -
            12*(512*(29*4992*6)) : ℕ) : ℚ)/(29*(Z:ℚ))) := sub_le_sub_left e _
      _ = _ := by ring
  calc _ ≤ acceptance P * (1 - ((29*2826625351680 - (614407+512*145)*(29*36) -
        12*(512*(29*4992*6)) : ℕ) : ℚ)/(29*(Z:ℚ))) := hl
    _ ≤ acceptance P * ((29*(Second.Zw:ℚ)/(29*(Z:ℚ))) * tilt) :=
        mul_le_mul_of_nonneg_left c2 hA0
    _ = (acceptance P * (29*(Second.Zw:ℚ)/(29*(Z:ℚ)))) * tilt := by ring
    _ ≤ freq P (data h) * tilt :=
        mul_le_mul_of_nonneg_right hf (by decide +kernel : 0 ≤ tilt)

theorem step (hK : InScanH H P) (n k : ℕ) :
    let a := 1-allowance n (k+1)
    let b := 1-allowance n k
    1-allowance (n+1) (k+1) ≤ a + (b-a)*(_root_.Alias29.U2754.DigestP.odds P Search.bare -
        freq P (lowerData h)) +
      (1-a)*freq P (data h) := by
  have c := (advance P h hK).1
  have r := mul_le_mul_of_nonneg_right (show 1-freq P (data h) ≤ RetryBudget.R by
    unfold RetryBudget.R;linarith) (pow_nonneg (by decide +kernel : 0 ≤ RetryBudget.R) n)
  have d := mul_le_mul_of_nonneg_right (advance P h hK).2
    (pow_nonneg (by decide +kernel : 0 ≤ tilt) k)
  have p := mul_nonneg (sub_nonneg.mpr (show freq P (lowerData h) ≤
      _root_.Alias29.U2754.DigestP.odds P Search.bare from
    (freq_hi P _).trans_eq (barePrice P).symm))
    (pow_nonneg (by decide +kernel : 0 ≤ tilt) (k+1))
  dsimp only [allowance]
  rw [pow_succ tilt,pow_succ RetryBudget.R]
  rw [pow_succ tilt] at p
  linarith only [r,d,p]

theorem point (n : ℕ) (s : Cache) (k : ℕ) (x : Answer) :
    let e := next P h t s k x
    k+1-s.1.card ≤ e.2-e.1.1.card + (miss P h t x).toNat := by
  unfold next
  dsimp only
  split
  · simp
  split
  next hm =>
    simp only [hm,Bool.toNat_true]
    omega
  split
  next e =>
    have hz := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp e).2
    simp only [card_erase_of_mem hz]
    have : 0 < s.1.card := card_pos.mpr ⟨_,hz⟩
    omega
  · simp

theorem nonnegative (n : ℕ) (s : Cache) (k : ℕ) : 0 ≤ prob P h t n s k := by
  unfold prob
  induction n generalizing s k with
  | zero => rw [scan]
  | succ n ih =>
    cases k with
    | zero => rw [scan]
    | succ k =>
      rw [scan]
      apply umean_nonneg
      intro x
      split
      · norm_num
      · exact add_nonneg le_rfl (ih _ _)

theorem lower (hK : InScanH H P) (n : ℕ) (s : Cache) (k r : ℕ) (hk : r+s.1.card ≤ k) :
    1-allowance n r ≤ prob P h t n s k := by
  induction n generalizing s k r with
  | zero =>
    refine le_trans ?_ (nonnegative P h t _ _ _)
    rw [allowance,pow_zero]
    exact sub_nonpos.mpr (le_add_of_nonneg_right (pow_nonneg (by decide +kernel : 0 ≤ tilt) _))
  | succ n ih =>
    cases r with
    | zero =>
      refine le_trans ?_ (nonnegative P h t _ _ _)
      rw [allowance,pow_zero]
      exact sub_nonpos.mpr (le_add_of_nonneg_left
        (pow_nonneg (by decide +kernel : 0 ≤ RetryBudget.R) _))
    | succ r =>
      cases k with
      | zero => omega
      | succ k =>
        let a := 1-allowance n (r+1)
        let b := 1-allowance n r
        have ba : b ≤ a := by
          unfold b a allowance
          exact sub_le_sub_left (add_le_add le_rfl
            (pow_le_pow_of_le_one (by decide +kernel) (by decide +kernel) (Nat.le_succ _))) _
        unfold prob
        rw [scan]
        refine le_trans (b:=umean Answer fun x =>
          (a + (b-a)*(if miss P h t x then 1 else 0)) +
            (1-a)*(if good P (data h) t x then 1 else 0)) ?_ ?_
        · rw [umean_add,umean_add,umean_const,umean_mul_left,umean_mul_left,missMean P h t,
            freq_eq P (data h) t]
          exact step P h hK n r
        apply umean_mono
        intro x
        have p := point P h t n s k x
        dsimp only at p
        by_cases g : good P (data h) t x
        · simp only [if_pos g]
          split <;> linarith only [ba]
        simp only [if_neg g,mul_zero,add_zero,zero_add]
        split
        next m =>
          rw [mul_one,add_sub_cancel]
          simp only [m,Bool.toNat_true] at p
          have z : r + (next P h t s k x).1.1.card ≤ (next P h t s k x).2 := by
            by_cases y : r=0
            · have e : (next P h t s k x).1.1.card ≤ s.1.card ∧ k ≤ (next P h t s k x).2 := by
                unfold next
                dsimp only
                split_ifs <;> simp [card_erase_le]
              omega
            omega
          exact ih _ _ _ z
        next m =>
          rw [mul_zero,add_zero]
          simp only [Bool.eq_false_iff.mpr m,Bool.toNat_false] at p
          exact ih _ _ (r+1) (by omega)

def tries := prob P h t (2^26) (f.top,∅) 26
theorem once (hK : InScanH H P) : 1 - tries P h t ≤ 1/2^272 := by
  have l := lower P h t hK (2^26) (f.top,∅) 26 21 (by
    have := h.2.2.2;dsimp;omega)
  refine (sub_le_comm.mp l).trans ?_
  rw [allowance]
  have r : RetryBudget.R^(2^26) ≤ 1/2^389 :=
    (le_add_of_nonneg_right (pow_nonneg
      (by decide +kernel : 0 ≤ RetryBudget.D) 26)).trans RetryBudget.perRequest
  exact (add_le_add r le_rfl).trans (by decide +kernel)
/-- The `K = 5713` instance of `once`. -/
theorem once_5713 (hK : InScanH 5713 P) : 1 - tries P h t ≤ 1/2^272 := once P h t hK
#print axioms advance
#print axioms step
#print axioms point
#print axioms once
#print axioms once_5713
end
end Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P
