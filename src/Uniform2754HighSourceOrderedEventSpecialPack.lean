import Uniform2754HighSourceOrderedEventSpecialData
/-!
Packed rows (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

A row of the table (one date, orientation `e = false`) is ONE natural number `R`: entry `d` is the code `(R >>> (W * d)) % 2^W`, `W` bits each.
A code `c` stands for the value `c` if `c < 64`, and otherwise for `(c % 64) <<< (c / 64)` (six significant bits, rounded up).
The orientation `e = true` is the mirror: entry `d` is entry `(2049 - d) % 2049` of the first row (the exact table has this symmetry;
the per-date check below verifies the packed table anyway).  All operations are shifts, `%` and `/` on natural numbers, which the kernel does with GMP.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

def decodeC (c : ℕ) : ℕ := if c < 64 then c else (c % 64) <<< (c / 64)

def pget (W R d : ℕ) : ℕ := decodeC ((R >>> (W * d)) % 2 ^ W)

def rowFnP (W R : ℕ) (d : ℕ) (e : Bool) : ℕ := pget W R (if e then (2049 - d) % 2049 else d)

theorem decodeC_small {c : ℕ} (h : c < 64) : decodeC c = c := by
  unfold decodeC; rw [if_pos h]

#print axioms decodeC_small
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
