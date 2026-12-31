import Uniform2754IncompleteD1AreaBands2752
import Uniform2754HighSourceOrbitFirstPhysical

/-! Collapse each area level to its two boundary spots and its interior.
See docs/reduction/D1AreaBands2752.md. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Suffix.AnyCut
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option Elab.async false
namespace Suffix.AnyCut.AreaBands2752

theorem interval {m : ℤ} (hm : 0 < m) (a b : ℚ) :
    (∏ x ∈ Icc 0 m, if x = 0 ∨ x = m then a else b) = a^2 * b^(m.toNat-1) := by
  have eq : Icc 0 m = insert 0 (insert m (Icc 1 (m-1))) := by
    ext x
    simp only [mem_Icc, mem_insert]
    omega
  have n : (0 : ℤ) ∉ insert m (Icc 1 (m-1)) := by
    simp only [mem_insert,mem_Icc]
    omega
  have e : m ∉ Icc 1 (m-1) := by simp
  have z : (Icc 1 (m-1)).card = m.toNat - 1 := by
    rw [Int.card_Icc]
    omega
  have mid : (∏ x ∈ Icc 1 (m-1), if x = 0 ∨ x = m then a else b) =
      ∏ _x ∈ Icc 1 (m-1), b := by
    apply prod_congr rfl
    intro x hx
    rw [mem_Icc] at hx
    exact if_neg (by omega)
  rw [eq, prod_insert n, prod_insert e, mid, prod_const, z]
  simp [sq,mul_assoc]

theorem levels {L : ℕ} (hL : 0 < L) (h : ℕ) (f : ℕ → ℕ → ℚ) :
    (∏ z ∈ slotsHere L h, f z.1 (slotWeight L h z)) =
    ∏ i ∈ range h, f i (2^(h-i-1))^2 * f i (2 * 2^(h-i-1))^(L * 2^i - 1) := by
  rw [slotsHere, prod_biUnion]
  · refine prod_congr rfl fun i _ => ?_
    rw [prod_image (by intro a _ b _ ha; exact (Prod.mk.inj ha).2)]
    have pos : 0 < (L : ℤ)*size i := mul_pos (by exact_mod_cast hL) (size_pos _)
    have sz (j : ℕ) : (size j).toNat = 2^j := by
      rw [show size j = ((2^j : ℕ) : ℤ) by simp [size], Int.toNat_natCast]
    have eq : ((L : ℤ)*size i).toNat = L * 2^i := by
      rw [show (L:ℤ)*size i = ((L * 2^i : ℕ) : ℤ) by simp [size], Int.toNat_natCast]
    have step : (size (h-i-1)).toNat = 2^(h-i-1) := sz _
    rw [← eq, ← interval pos]
    refine prod_congr rfl fun x _ => ?_
    simp only [slotWeight,step]
    split <;> simp
  · intro i _ j _ ne
    apply disjoint_left.mpr
    intro z hi hj
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    obtain ⟨y,_,hy⟩ := mem_image.mp hj
    exact ne (Prod.mk.inj hy).1.symm

def ceiling (r i : ℕ) : ℚ := if r = 0 then 0 else (word r i : ℚ) / den r

def fee (B p x : ℚ) (r i d : ℕ) : ℚ :=
  1 + p * ((B^d - 1) * (1 + x * ceiling r i))

def product (L h r : ℕ) (B p x : ℚ) : ℚ :=
  ∏ i ∈ range h, fee B p x r i (2^(h-i-1))^2 *
    fee B p x r i (2 * 2^(h-i-1))^(L * 2^i - 1)

theorem bound {L h r : ℕ} (hL : 0 < L) (hh : h ≤ 7) (hr : r ≠ 1) (top : r ≤ 28)
    {B p x : ℚ} (hb : 1 ≤ B) (hp : 0 ≤ p) (hx : 0 ≤ x) :
    (∏ z ∈ slotsHere L h, (1 + p * ((B^(slotWeight L h z) - 1) *
      (1 + x * labelPrice Terminal.grid r z.1)))) ≤ product L h r B p x := by
  unfold product
  rw [← levels hL h (fee B p x r)]
  refine prod_le_prod (fun z _ => ?_) (fun z hz => ?_)
  · have hd : 0 ≤ B^(slotWeight L h z) - 1 := sub_nonneg.mpr (one_le_pow₀ hb)
    unfold labelPrice
    positivity
  have hi := ((slotsMem z).mp hz).1.trans_le hh
  have le : labelPrice Terminal.grid r z.1 ≤ ceiling r z.1 := by
    by_cases e : r = 0
    · simp [e,label_zero,ceiling]
    rw [ceiling, if_neg e]
    exact label_le (by omega) top hi
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left le hx))
      (sub_nonneg.mpr (one_le_pow₀ hb))) hp)

end Suffix.AnyCut.AreaBands2752
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
