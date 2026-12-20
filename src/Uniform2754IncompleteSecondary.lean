import Uniform2754OrdinaryGap

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Secondary
open Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

def height (t L : ℕ) := min (35-t) (10-Nat.clog 2 L)

private theorem limits : ∀ q : Fin 25, ∀ u : Fin 35, gapLimit (q.val+4) (u.val+12) ≤ 36 := by
  decide +kernel

theorem bound {q t : ℕ} (lo : 4 ≤ q) (hi : q ≤ 28) (l : 12 ≤ t) (u : t ≤ 46) :
    gapLimit q t ≤ 36 := by
  simpa only [Nat.sub_add_cancel lo,Nat.sub_add_cancel l] using
    limits ⟨q-4,by omega⟩ ⟨t-12,by omega⟩

variable {n t L : ℕ} {f : FrameOf} {p : Tapes (Fin n)}

theorem width (lim : L ≤ 36) : (L:ℤ)*size (height t L) ≤ 1024 := by
  have small : ∀ v : Fin 37, v.val * 2^(10-Nat.clog 2 v.val) ≤ 1024 := by decide +kernel
  have a : L * 2^(10-Nat.clog 2 L) ≤ 1024 := small ⟨L,by omega⟩
  refine le_trans (mul_le_mul_of_nonneg_left (size_mono (min_le_right (35-t) _)) (by omega : (0:ℤ) ≤ L)) ?_
  unfold size
  exact_mod_cast a

theorem selected (lo : 4 ≤ n) (hi : n ≤ 28) (l : 1 ≤ t) (u : t+11 < 46)
    (r : Many.roots f p (t+11) (46-(t+11)) L) (pos : 0 < L) :
    let j := height t L
    Many.Packed f p (t+11) j L (min (gapLimit n (t+11+j):ℤ) (L*size j)) := by
  have h := rootLimit (by omega) hi (by omega) u r
  have m := bound lo hi (by omega : 12 ≤ t+11) u.le
  exact forest (by omega) hi (by omega) r (by omega) _ (by unfold height; omega)
    (width (by omega))

theorem short (lo : 4 ≤ n) (hi : n ≤ 28) (l : 1 ≤ t) (u : t+11 ≤ 46)
    (pos : 0 < L) (cap : L ≤ 8) :
    2*gapLimit n (t+11+height t L) < L*2^height t L := by
  have h : Nat.clog 2 L ≤ 3 := by interval_cases L <;> decide
  have m := bound lo hi (by omega : 12 ≤ t+11+height t L) (by unfold height; omega)
  by_cases last : t+11+height t L = 46
  · rw [last,gapLimit,if_pos rfl, mul_zero]; positivity
  have v : 7 ≤ height t L := by unfold height at *; omega
  have w : 128 ≤ 2^height t L := Nat.pow_le_pow_right (by decide : 0 < 2) v
  have z := Nat.mul_le_mul_right (2^height t L) pos
  omega

theorem grid (g i j h : ℕ) :
    i * 2^(j-h) ≤ g ↔ i ≤ g / 2^(j-h) :=
  (Nat.le_div_iff_mul_le (by positivity)).symm

#print axioms selected
#print axioms short
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Secondary
