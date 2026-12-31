import Uniform2752LargeSweep
import Uniform2752SpillWire
import Uniform2754PairedHighDuoSchedule
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
namespace HeavyBillParts
theorem both_le : 10^6 * largeBill (during bothRate) ≤ 109 * 4002 / 4379 := by
 have h := Uniform2754.PairedHigh.Caps.Duo.scheduled109
 rw [Uniform2754.PairedHigh.scaleBill] at h
 unfold Uniform2754.scale at h
 linarith
theorem hH1_of_rows (A : (k : Fin 3) → (n : ℕ) → Bucket n → Ticket → Prop)
  (hs : ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ 46 ≤ i + 1 then
    2^20 * 10^6 * weightW k (i+1) * unionProb k (i+1) else 0) ≤ 5284316)
  (he : ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ i + 1 < 46 then
    2^20 * 10^6 * weightW k (i+1) * (prob (i+1) (fun a r => ¬ A k (i+1) a r) +
      ∑ j ∈ range 26, prob (i+1) (fun a r => deepAt j k (i+1) a r ∧ A k (i+1) a r)) else 0)
      ≤ 390492639)
  (hm : ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ i + 1 < 46 then
    2^20 * 10^6 * weightW k (i+1) *
      ∑ j ∈ Ico 26 36, prob (i+1) (fun a r => deepAt j k (i+1) a r ∧ A k (i+1) a r)
    else 0) ≤ 9286386)
  (hf : ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ i + 1 < 46 then
    2^20 * 10^6 * weightW k (i+1) * ∑ j ∈ Ico 36 44, prob (i+1) (deepAt j k (i+1))
    else 0) ≤ 114961936) :
  10^6 * largeBill coreHeavy ≤ 71358/100 := by
 have hb := both_le
 have hd := large_note A hs he hm hf
 rw [coreSplit, mul_add]
 have hsum : (109 * 4002 / 4379 : ℚ) + 520025277 / 2^20 ≤ 71358/100 := by norm_num
 linarith
theorem hH1_of_inputs (Rp : Fin 3 → ℕ → ℚ)
  (hR : ∀ (k : Fin 3) (i : ℕ), live k i → 46 ≤ i + 1 →
    prob (i+1) (fun a r => Event.regular k a r) ≤ Rp k (i+1))
  (h16 : sweepSum Rp 0 ≤ 1199707) (h32 : sweepSum Rp 1 ≤ 4037459)
  (h64 : sweepSum Rp 2 ≤ 47150)
  (A : (k : Fin 3) → (n : ℕ) → Bucket n → Ticket → Prop)
  (B₁ B₂ : (k : Fin 3) → (n : ℕ) → Ticket → Fin n → Finset Ticket)
  (B₃ : (k : Fin 3) → (n : ℕ) → Ticket → Fin 10 → Fin n → Finset Ticket)
  (B₄ : (k : Fin 3) → (n : ℕ) → Ticket → Fin 11 → Fin n → Finset Ticket)
  (h₁ : ∀ k n r l, ((B₁ k n r l).card : ℚ) ≤ Fintype.card Ticket * (1 / ((16 * 2^k.val : ℕ) : ℚ)))
  (h₂ : ∀ k n r l, ((B₂ k n r l).card : ℚ) ≤
    Fintype.card Ticket * (1 / (16 * ((16 * 2^k.val : ℕ) : ℚ))))
  (h₃ : ∀ k n r b l, ((B₃ k n r b l).card : ℚ) ≤ Fintype.card Ticket * (1 / 2048))
  (h₄ : ∀ k n r b l, ((B₄ k n r b l).card : ℚ) ≤ Fintype.card Ticket * (1 / 1024))
  (cover : ∀ k n a r, ¬ A k n a r →
    34 ≤ (_root_.Uniform2752.Spill.hits (B₁ k n r) a).card ∨
    19 ≤ (_root_.Uniform2752.Spill.hits (B₂ k n r) a).card ∨
    (∃ b, 13 ≤ (_root_.Uniform2752.Spill.hits (B₃ k n r b) a).card) ∨
    ∃ b, 15 ≤ (_root_.Uniform2752.Spill.hits (B₄ k n r b) a).card)
  (rest : ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ i + 1 < 46 then
    2^20 * 10^6 * weightW k (i+1) *
      ∑ j ∈ range 26, prob (i+1) (fun a r => deepAt j k (i+1) a r ∧ A k (i+1) a r) else 0)
    ≤ 390189042)
  (hm : ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ i + 1 < 46 then
    2^20 * 10^6 * weightW k (i+1) *
      ∑ j ∈ Ico 26 36, prob (i+1) (fun a r => deepAt j k (i+1) a r ∧ A k (i+1) a r)
    else 0) ≤ 9286386)
  (hf : ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ i + 1 < 46 then
    2^20 * 10^6 * weightW k (i+1) * ∑ j ∈ Ico 36 44, prob (i+1) (deepAt j k (i+1))
    else 0) ≤ 114961936) :
  10^6 * largeBill coreHeavy ≤ 71358/100 := by
 have hs := sweep_row Rp hR h16 h32 h64
 have he := he_of_counts A B₁ B₂ B₃ B₄ h₁ h₂ h₃ h₄ cover rest
 have he' := he.trans (by norm_num : (303597 : ℚ) + 390189042 ≤ 390492639)
 exact hH1_of_rows A hs he' hm hf
#print axioms both_le
#print axioms hH1_of_rows
#print axioms hH1_of_inputs
end HeavyBillParts
end
end Short2755.Primary.RootGame.Alias29.Reentry
