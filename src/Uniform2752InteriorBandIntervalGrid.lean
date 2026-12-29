import Uniform2752InteriorBandTariff
import Mathlib

/-! Number the ordinary intervals of a given width. The two boundary
intervals have extreme indices. A smaller internal interval is
excluded if its center is strictly inside the larger interval. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Grid
open Finset Uniform2752InteriorBandTariff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

def width (i : Fin 8) : ℕ := 2^i.val

theorem constants : ∀ i : Fin 8, 0 < width i ∧
    (width i = 1 ∨ W (width i) = 256 / width i + 1) ∧
    ∀ r : Fin 8, i < r → width i < width r ∧ width i ∣ width r ∧
      width i ∣ width r / 2 ∧ width i ∣ 256 := by
  decide +kernel

def start (i : Fin 8) (j : ℕ) : ℕ :=
  if j = 0 then 0 else if j+1 = W (width i) then 256 - width i
  else j * width i - width i / 2

def cells (i : Fin 8) (j : ℕ) := Ico (start i j) (start i j + width i)

theorem aligned (i r : Fin 8) (lt : i < r) (j : ℕ) : width i ∣ start r j := by
  obtain ⟨_,d,h,a⟩ := (constants i).2.2 r lt
  unfold start
  split
  · exact dvd_zero _
  split
  · exact Nat.dvd_sub a d
  exact Nat.dvd_sub (dvd_mul_of_dvd_right d _) h

theorem contained {w a b j : ℕ} (ha : w ∣ a) (hb : w ∣ b)
    (lo : a / w < j) (hi : j < a / w + b / w) (pos : 0 < w) :
    Ico (j*w-w/2) (j*w-w/2+w) ⊆ Ico a (a+b) := by
  have lower := Nat.mul_le_mul_right w lo
  have upper := Nat.mul_le_mul_right w hi
  rw [Nat.succ_mul,Nat.div_mul_cancel ha] at lower
  rw [Nat.succ_mul,add_mul,Nat.div_mul_cancel ha,Nat.div_mul_cancel hb] at upper
  exact Ico_subset_Ico (by omega) (by omega)

def cut (i r : Fin 8) (x : ℕ) :=
  Ico (start r x / width i + 1) (start r x / width i + width r / width i)

theorem excluded {i r : Fin 8} (lt : i < r) (large : width i ≠ 1)
    {x : ℕ} (size : start r x + width r ≤ 256) {j : ℕ} (hj : j ∈ cut i r x) :
    j ∈ range (W (width i)) ∧ cells i j ⊆ cells r x := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp hj
  obtain ⟨pos,wid,all⟩ := constants i
  obtain ⟨_,d,_,_⟩ := all r lt
  have a := aligned i r lt x
  have bound : start r x / width i + width r / width i ≤ 256 / width i := by
    rw [Nat.le_div_iff_mul_le pos,add_mul,Nat.div_mul_cancel a,Nat.div_mul_cancel d]
    exact size
  have eq := wid.resolve_left large
  refine ⟨mem_range.mpr (by omega),?_⟩
  have nz : j ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (Nat.succ_pos _) lo)
  unfold cells
  rw [show start i j = j * width i - width i / 2 by
    rw [start,if_neg nz,if_neg (by omega)]]
  exact contained a d lo hi pos

#print axioms excluded
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Grid
