import Uniform2754OrderedMarkerAge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Ordered
open Contacts _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

variable {a w : Path} {i j r b : ℕ} {x : ℤ}

def units (lag stop r b : ℕ) : ℕ :=
  if stop < r+12 then 2 * 2^tag b
  else if lag ≠ 0 ∧ stop < r+16 then
    if lag = 3 ∧ tag b ≠ 0 then 4 else 2
  else 1

theorem eligible {stop lag m : ℕ} (mark : markAt a w i j x)
    (legal : j+2 ≤ m) (short : m ≤ 10)
    (e : Released a w r b) (hr : r ≤ i+1) (hb : b ≤ 4)
    (date : stop = i+1+lag) (late : lag ≤ 3) :
    (stop < r+4 → (if lag = 0 then 9-tag b else 7+lag) ≤ m) ∧
    (stop < r+8 → 5+lag-tag b ≤ m) ∧
    2^(11-(i+1-r+j)) ≤ units lag stop r b := by
  have h := age mark (by omega) e hr hb
  have t : tag b ≤ 2 := min_le_right _ _
  refine ⟨fun _ => ?_,fun _ => by omega,?_⟩
  · split <;> omega
  unfold units
  split
  · rw [mul_comm,←pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  split
  · split
    · exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 11-(i+1-r+j) ≤ 2 by omega)
    · exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 11-(i+1-r+j) ≤ 1 by omega)
  rw [show 11-(i+1-r+j) = 0 by omega,pow_zero]

#print axioms eligible
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Ordered
