import Uniform2754CarrierOffset

/-! Store only the block of return digits for the selected early count.
A single comparison per destination checks all 29 digits. -/
namespace Uniform2754.CarrierRawMenu
open CarrierDerivative Finset

def blockAt (B e z : ℕ) := z / B^(29*e) % B^29

theorem blockAt_read (B e z l : ℕ) (hl : l < 29) :
    blockAt B e z / B^l % B = z / B^(l+29*e) % B := by
  have h : B^29 = B^l * B^(29-l) := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
  rw [blockAt,h,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega)),
    Nat.div_div_eq_div_mul,← pow_add,Nat.add_comm (29*e)]

def blocksOK (fs : List Slot) (a e B : ℕ) (w : ℕ → ℕ) :=
  every (fun j => decide (w j = blockAt B e (runAt fs a B j))) 29

def quoteAt (B : ℕ) (w : ℕ → ℕ) (j x : ℕ) :=
  if j < 29 then
    if w j = 0 then 0 else total (fun l => w j / B^l % B * x^l) 29
  else 0

theorem quoteAt_eq {fs : List Slot} {a e B : ℕ} {w : ℕ → ℕ}
    (ok : blocksOK fs a e B w = true) (j x : ℕ) :
    quoteAt B w j x = reprice B (runAt fs a B) 0 j e x := by
  rw [quoteAt,reprice,Nat.zero_add]
  split
  · rename_i hj
    have eq := of_decide_eq_true (every_true _ ok j hj)
    have z : total (fun l => w j / B^l % B * x^l) 29 =
        total (fun l => runAt fs a B j / B^(l+29*e) % B * x^l) 29 := by
      rw [total_eq,total_eq]
      refine sum_congr rfl fun l hl => ?_
      rw [eq,blockAt_read _ _ _ _ (mem_range.mp hl)]
    rw [← z]
    split
    · rename_i hz
      simp [total_eq,hz]
    · rfl
  · rfl

noncomputable def withBlocks (fs : List Slot) (a e B : ℕ) (w : ℕ → ℕ)
    (len : fs.length ≤ 4) (small : fits fs a B = true)
    (ok : blocksOK fs a e B w = true) : Checked :=
  checkedMenu [] fs a e (fun v => quoteAt B w (v+e)) (by
    intro v x
    rw [quoteAt_eq ok]
    exact (certify [] fs a e B len small).valid v x)

#print axioms withBlocks
end Uniform2754.CarrierRawMenu
