import Uniform2754LightMode
import Uniform2754LightModeQuote

/-! UNTESTED. Init-only packed reader of the root words (zero arrivals, first arrival kind). `shiftRead bits z r`
reads the `r`-th `bits`-wide limb of `z` with a shift and a mask, `rootMatrix h t` is the narrow light matrix
`modeMatrixN 16 0 0 0` at the two moduli, and `rootRead k s h t` is the word at outer index `k` and inner index
`s`. For unpaid words (`h = false`) with tag below two the word is zero (`rootRead_false_low`), so only six
words can be live: `false 2`, `false 3` and `true 0..3` (`liveRead`, `liveSix`, `liveRead_eq`).
No `sorry`. -/
namespace Uniform2754.LightRootRead
open Uniform2754.LightMode

def shiftRead (bits z r : Nat) : Nat := (z >>> (bits*r)) % 2^bits

def rootMatrix (h : Bool) (t : Nat) : Nat :=
  modeMatrixN 16 0 0 0 (2^512) (2^14848) 28 false false h t

def rootRead (k s : Nat) (h : Bool) (t : Nat) : Nat :=
  shiftRead 512 (shiftRead 14848 (rootMatrix h t) k) s

theorem shiftRead_zero (bits r : Nat) : shiftRead bits 0 r = 0 := by
  simp [shiftRead, Nat.shiftRight_eq_div_pow]

theorem rootMatrix_false_low (t : Nat) (ht : t < 2) : rootMatrix false t = 0 := by
  unfold rootMatrix
  rw [modeMatrixN_low (ht := ht)]
  simp [modeQuoteN]

theorem rootRead_false_low (k s t : Nat) (ht : t < 2) : rootRead k s false t = 0 := by
  unfold rootRead
  rw [rootMatrix_false_low t ht, shiftRead_zero, shiftRead_zero]

def liveRead (k s : Nat) (h : Bool) (t : Nat) : Nat :=
  if h = false ∧ t < 2 then 0 else rootRead k s h t

theorem liveRead_eq (k s : Nat) (h : Bool) (t : Nat) : liveRead k s h t = rootRead k s h t := by
  unfold liveRead
  split
  · rename_i c
    rw [c.1]
    exact (rootRead_false_low k s t c.2).symm
  · rfl

def liveSix (k s : Nat) : List Nat :=
  [rootRead k s false 2, rootRead k s false 3, rootRead k s true 0, rootRead k s true 1,
    rootRead k s true 2, rootRead k s true 3]

#print axioms shiftRead_zero
#print axioms rootMatrix_false_low
#print axioms rootRead_false_low
#print axioms liveRead_eq
end Uniform2754.LightRootRead
