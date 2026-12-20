import Uniform2754IncompleteTop32
import Uniform2754IncompleteCollapseTop
import Uniform2754IncompleteEntry32Data
/-!
The entry of the one-block fold at cut 32 of the Incomplete suffix (judeallred-f1, CH40b).

`entry32_le`: for every entry weight `w`, the entry of the exact fold `[32]` from the seed is at
most `∑ I J, w I J · E32[I][J] / 2^120`.  This is the cut-32 counterpart of
`IncompleteEntry28.entry28_le`: the source reads the cut-32 vector through the same two degrees
(names of the latest word with its centers, older names) with the divisor `k!`.

Proof.  `rowBound` and `reach32` bound the fold by the stored vector `Top32`, which lives on the
states `(k, a, u, 0, 0)` (`entry_two`).  The sum over `(k, a)` is regrouped by `I = k + a`
(`IncompleteEntryEval.sum_shift_le`; the stored rows with `k + a ≥ 30` are zero, `z_ok`), and each
`(I, J)` is one integer comparison of `IncompleteEntry32Data` (`e32_I`).
-/
namespace Uniform2754.IncompleteEntry32

open Finset BlockFold IncompleteBlockFold IncompleteSlots IncompleteCells IncompleteWordEval IncompleteTopEval
  IncompleteLaw IncompleteCollapseTop IncompleteEntryEval IncompleteTop32 IncompleteTop32Data
  IncompleteEntry32Data

/-- The entry of a vector with no name in the two oldest windows. -/
theorem entry_two (w : ℕ → ℕ → ℚ≥0) (tv : ℕ → ℕ → ℕ → ℚ≥0) :
    entry 29 w (two tv)
      = ∑ k ∈ range 30, ∑ a ∈ range 30, ∑ u ∈ range 30, w (k + a) u * (k.factorial : ℚ≥0)⁻¹ * tv k a u := by
  unfold entry EntryMix states
  rw [sum_image]
  · simp only [sum_product]
    refine sum_congr rfl fun k _ => sum_congr rfl fun a _ => sum_congr rfl fun u _ => ?_
    rw [sum_eq_single 0, sum_eq_single 0]
    · simp [waveWt, two]
    · intro d _ hd
      simp [two, hd]
    · simp
    · intro c _ hc
      exact sum_eq_zero fun d _ => by simp [two, hc]
    · simp
  · intro x _ y _ h
    simp only [Cut.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 (Prod.ext h4 h5)))

/-- The stored cut-32 vector by its three coordinates. -/
noncomputable def tv32 (k a u : ℕ) : ℚ≥0 := (topNum TP k a u : ℚ≥0) / 2 ^ FT

theorem top32_two : Top32 = two tv32 := by
  funext s
  unfold Top32 two tv32 IncompleteTop32.row topNum
  rfl

theorem tv32_zero (k a u : ℕ) (hk : k < 30) (ha : a < 30) (h : 30 ≤ k + a) : tv32 k a u = 0 := by
  have hz := z_ok
  unfold zChk at hz
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hz
  unfold tv32 topNum
  rw [hz 0 (by norm_num) k hk a ha h, hz 1 (by norm_num) k hk a ha h, hz 2 (by norm_num) k hk a ha h]
  simp [dg]

/-- One entry of the table, in fractions. -/
theorem e32_le (I J : ℕ) (hI : I < 30) (hJ : J < 30) :
    ∑ k ∈ range 30, (if k ≤ I ∧ 0 + I ≤ 29 then (k.factorial : ℚ≥0)⁻¹ * tv32 k (I - k) J else 0)
      ≤ (look E32 I J : ℚ≥0) / 2 ^ 120 := by
  have h1 : e32Chk TP E32 I = true := e32_all I hI
  unfold e32Chk at h1
  rw [List.all_eq_true] at h1
  have h2 := of_decide_eq_true (h1 J (List.mem_range.mpr hJ))
  unfold e32Num at h2
  rw [sum_map_range] at h2
  have hD : (0 : ℚ≥0) < ((Nat.factorial 29 * 2 ^ 128 : ℕ) : ℚ≥0) := by exact_mod_cast Nat.mul_pos (Nat.factorial_pos 29) (by positivity)
  have key : ∑ k ∈ range 30, (if k ≤ I ∧ 0 + I ≤ 29 then (k.factorial : ℚ≥0)⁻¹ * tv32 k (I - k) J else 0)
      = ((∑ k ∈ range 30, (if k ≤ I then topNum TP k (I - k) J * (Nat.factorial 29 / k.factorial) else 0) : ℕ) : ℚ≥0)
          / ((Nat.factorial 29 * 2 ^ 128 : ℕ) : ℚ≥0) := by
    rw [Nat.cast_sum, sum_div]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    by_cases hkI : k ≤ I
    · rw [if_pos ⟨hkI, by omega⟩, if_pos hkI]
      unfold tv32
      rw [FT_eq]
      have hdvd : k.factorial ∣ Nat.factorial 29 := Nat.factorial_dvd_factorial (by omega)
      have hk0 : (k.factorial : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [Nat.cast_mul, Nat.cast_div hdvd hk0, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have h29 : ((Nat.factorial 29 : ℕ) : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 29)
      field_simp
    · rw [if_neg (fun h => hkI h.1), if_neg hkI, Nat.cast_zero, zero_div]
  rw [key, div_le_div_iff₀ hD (by positivity)]
  exact_mod_cast h2

/-- **The stored cut-32 vector under the entry weights.** -/
theorem top32_entry_le (w : ℕ → ℕ → ℚ≥0) :
    entry 29 w Top32 ≤ ∑ I ∈ range 30, ∑ J ∈ range 30, w I J * ((look E32 I J : ℚ≥0) / 2 ^ 120) := by
  rw [top32_two, entry_two]
  calc ∑ k ∈ range 30, ∑ a ∈ range 30, ∑ u ∈ range 30, w (k + a) u * (k.factorial : ℚ≥0)⁻¹ * tv32 k a u
      = ∑ k ∈ range 30, ∑ u ∈ range 30, ∑ a ∈ range 30, w (k + a) u * (k.factorial : ℚ≥0)⁻¹ * tv32 k a u :=
        sum_congr rfl fun k _ => sum_comm
    _ = ∑ u ∈ range 30, ∑ k ∈ range 30, ∑ a ∈ range 30, w (k + a) u * (k.factorial : ℚ≥0)⁻¹ * tv32 k a u :=
        sum_comm
    _ = ∑ u ∈ range 30, ∑ k ∈ range 30, ∑ a ∈ range 30,
          (if 0 + a + k ≤ 29 then w (a + k) u * ((k.factorial : ℚ≥0)⁻¹ * tv32 k a u) else 0) := by
        refine sum_congr rfl fun u _ => sum_congr rfl fun k hk => sum_congr rfl fun a ha => ?_
        rw [mem_range] at hk ha
        split_ifs with hc
        · rw [add_comm a k, mul_assoc]
        · rw [tv32_zero k a u hk ha (by omega), mul_zero]
    _ ≤ ∑ u ∈ range 30, ∑ I ∈ range 30, w I u
          * ∑ k ∈ range 30, (if k ≤ I ∧ 0 + I ≤ 29 then (k.factorial : ℚ≥0)⁻¹ * tv32 k (I - k) u else 0) :=
        sum_le_sum fun u _ => sum_shift_le 0 (fun i => w i u) (fun k a => (k.factorial : ℚ≥0)⁻¹ * tv32 k a u)
    _ = ∑ I ∈ range 30, ∑ J ∈ range 30, w I J
          * ∑ k ∈ range 30, (if k ≤ I ∧ 0 + I ≤ 29 then (k.factorial : ℚ≥0)⁻¹ * tv32 k (I - k) J else 0) := sum_comm
    _ ≤ _ := sum_le_sum fun I hI => sum_le_sum fun J hJ =>
        mul_le_mul' le_rfl (e32_le I J (mem_range.mp hI) (mem_range.mp hJ))

section Entry

variable (capf : ℕ → ℕ → ℕ → ℕ) (hc : IncompleteSlotRoots.CapOk capf)
  (virt : ℕ → ℕ → ℚ≥0)
  (hv : ∀ i h, i + h ≤ 29 → virt i h * (h.factorial : ℚ≥0) ≤ (look Vs i h : ℚ≥0) * 2 ^ (11 * h) / 2 ^ FV)

include hc hv in
/-- **The entry of the one-block fold at cut 32**, for every entry weight. -/
theorem entry32_le (blocks : ℕ → Block) (h32 : blocks 32 = block32 29 (groups capf 32 28 29)) (w : ℕ → ℕ → ℚ≥0) :
    entry 29 w (foldVal (fun b => kernel (blocks b)) [32] (seed virt))
      ≤ ∑ I ∈ range 30, ∑ J ∈ range 30, w I J * ((look E32 I J : ℚ≥0) / 2 ^ 120) :=
  (rowBound blocks [32] 29 w (reach32 capf hc virt hv blocks h32)).trans (top32_entry_le w)

end Entry

#print axioms entry_two
#print axioms top32_entry_le
#print axioms entry32_le

end Uniform2754.IncompleteEntry32
