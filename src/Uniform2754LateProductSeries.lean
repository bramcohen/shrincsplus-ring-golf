import Uniform2754LateProductFast
import Uniform2754LateProductRoot
import Uniform2754LateProductRowChecks
import Uniform2754LateProductRates

/-! Lift the checked integer recurrence at blocks zero through seven to the
rational series bound. The final page is supplied by the terminal proof. -/
namespace Uniform2754.LateProduct
open Short2755.Primary.RootGame.Alias29.Reentry
open Paired Paired.Forest.Single.Prefix
open Paired.Forest.Single.Prefix.Mixed
open Paired.Forest.Single.Prefix.Mixed.Packed
open Finset
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1024

def stepCost (C : Witness) (n u c b : ℕ) : Cost := fun i k =>
  (costAt C b i k : ℚ) / 2^212

structure SeriesChecks (C : Witness) (n u c : ℕ) : Prop where
  setup : setupOK C n u c = true
  proof : ∃ A : Fast.Bank, Fast.ValidRates A ∧
    (∀ b, 1 ≤ b → b < 8 → ∀ i k, k ≤ n → fullOK C (Fast.run A) n u c b i k = true) ∧
    ∀ k ≤ n, firstOK C (Fast.zero A) n u c k = true

theorem SeriesChecks.ofRows {C : Witness} {n u c : ℕ} {A : Fast.Bank}
    (valid : Fast.ValidRates A) (checks : Fast.RowChecks A C n u c) : SeriesChecks C n u c :=
  ⟨checks.setup, A, valid, checks.rows, checks.initial⟩

theorem SeriesChecks.terminal_setup {C : Witness} {n u c : ℕ} (checks : SeriesChecks C n u c) :
    bankOK (proposed n u c 8) ∧
      (factorsToRates (finalFactors (proposed n u c 8)) u 8).plain.fits := by
  have ok := checks.setup
  simp only [setupOK, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1 7 (by decide), ok.1.2⟩

private theorem large_of_ok {a : Params} (h : bankOK a) : a.bank.large := by
  simp only [bankOK] at h
  simp only [Bank.large, Params.bank, le_div_iff₀ (by positivity : (0:ℚ) < 2^22), one_mul]
  exact_mod_cast h

private theorem allowance {v w S : ℕ} (h : v+1 ≤ w) (hs : 2^212 ≤ S) :
    (v:ℚ)/2^212 + 1/(S:ℚ) ≤ (w:ℚ)/2^212 := by
  have hs' : (2:ℚ)^212 ≤ S := by exact_mod_cast hs
  have hv : (v:ℚ)+1 ≤ w := by exact_mod_cast h
  refine le_trans (add_le_add_right (one_div_le_one_div_of_le (by positivity) hs') _) ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right hv (by positivity)

private theorem checked_row {n u b k S : ℕ} {i : Bool} {a d : Params} {C : Witness}
    {A : Fast.Bank} (valid : Fast.ValidRates A) (hu : Width u)
    (hn : n ≤ 28) (hk : k ≤ n) (hb : b < 8) (pos : 1 ≤ b) (hs : 2^212 ≤ S)
    (fit : (factorsToRates (ordinaryFactors a d) u b).plain.fits)
    (ok : accepts (factorsToRates (ordinaryFactors a d) u b) (n-k) (costAt C b i k)
      (Fast.run A n u b k i d.X d.P (C (b+1))) = true) :
    ∃ cap : ℚ, Certified (n-k) u b (ratio a.bank d.bank)
      (contraction K u b k i d.bank (fun o s => (costAt C (b+1) o s : ℚ)/2^212)) cap ∧
        cap + 1/(S:ℚ) ≤ (costAt C b i k : ℚ)/2^212 := by
  unfold accepts at ok
  split at ok
  · contradiction
  · rename_i w hw
    split at ok
    · contradiction
    · rename_i v hv
      refine ⟨(v:ℚ)/2^212, ?_, allowance (of_decide_eq_true ok) hs⟩
      rw [← regularRatio]
      refine certify (ordinaryFactors a d).safe (adequate _ u b fit) ?_ hv
      intro e l h
      exact Fast.run_bound valid hu hn hb pos hw d.bank rfl rfl e l (by omega)

private theorem start_spec {w : Option ℕ} {v : ℕ} (ok : startOK v w = true) :
    ∃ y, w = some y ∧ Digits.get (2^768) y 0 + 1 ≤ v := by
  cases w with
  | none => contradiction
  | some y => exact ⟨y, rfl, of_decide_eq_true ok⟩

private theorem checked_start {n u k S : ℕ} {a : Params} {C : Witness}
    {A : Fast.Bank} (valid : Fast.ValidRates A) (hu : Width u)
    (hn : n ≤ 28) (hk : k ≤ n) (hs : 2^212 ≤ S)
    (ok : startOK (costAt C 0 false k) (Fast.zero A n u k a.X a.P (C 1)) = true) :
    contraction K u 0 k false a.bank (fun o s => (costAt C 1 o s : ℚ)/2^212) 0 0 +
      1/(S:ℚ) ≤ (costAt C 0 false k : ℚ)/2^212 := by
  obtain ⟨w,hw,le⟩ := start_spec ok
  refine le_trans ?_ (allowance le hs)
  exact add_le_add_left (Fast.zero_bound valid hu hn hk hw a.bank rfl rfl) _

private theorem sum_cells (f : ℕ → ℕ) (n : ℕ) :
    addCells f n = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp [addCells]
  | succ n ih => rw [addCells, ih, sum_range_succ]

private theorem average_price {C : Witness} {n u c : ℕ} (hu : Width u) (h : priceOK n u c C) :
    average n u (stepCost C n u c 0 false) ≤ ((price n u c : ℚ)+1)/2^192 := by
  have up : 0 < u := by rcases hu with rfl | rfl | rfl <;> decide
  have he : average n u (stepCost C n u c 0 false) =
      (totalCost n u C : ℚ) / 2^212 / (u:ℚ)^n := by
    simp only [average, stepCost, totalCost, sum_cells, Nat.cast_sum, Nat.cast_mul,
      Nat.cast_pow, sum_div, mul_div_assoc]
  rw [he]
  have hp : (totalCost n u C : ℚ) ≤
      ((price n u c : ℚ)+1) * ((u:ℚ)^n * 2^20) := by
    unfold priceOK at h
    exact_mod_cast h
  refine le_trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hp
    (by positivity)) (by positivity)) ?_
  field_simp
  norm_num

theorem series_start {C : Witness} {n u c S : ℕ} {T : Packed.Page} (hu : Width u) (hn : n ≤ 28)
    (_lo : 7 ≤ n) (_hc : c < 2) (hs : 2^212 ≤ S) (checks : SeriesChecks C n u c)
    (last : Dominated n S (proposed n u c 8).bank (stepCost C n u c 8) T.detailed) :
    starting u n false (decode S (atBlock u n 8 (allFine n) T 0).detailed) ≤
      ((price n u c : ℚ)+1)/2^192 := by
  have ok := checks.setup
  simp only [setupOK, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨banks, links⟩, _⟩, priceOK'⟩ := ok
  obtain ⟨A, valid, rows, initial⟩ := checks.proof
  have spec : KernelSpec K := ⟨subtotal_eq, K_lt⟩
  refine le_trans (root_le (B := fun b => (proposed n u c b).bank)
    (C := stepCost C n u c) (T := T) spec hu hn (lt_of_lt_of_le (by positivity) hs) ?_ last)
    (average_price hu priceOK')
  constructor
  · intro b h hb
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    exact large_of_ok (banks j (by omega))
  · intro b h hb
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    change ((proposed n u c (j+1)).P : ℚ)/2^22 = ((proposed n u c (j+2)).Q : ℚ)/2^22
    rw [(links j (by omega)).1]
  · intro b i k
    unfold stepCost
    positivity
  · intro b h hb i k hk
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    exact checked_row (C := C) valid hu hn hk hb h hs (links j (by omega)).2
      (rows _ h hb i k hk)
  · intro k hk
    exact checked_start (C := C) (a := proposed n u c 1) valid hu hn hk hs
      (initial k hk)

#print axioms series_start
end Uniform2754.LateProduct
