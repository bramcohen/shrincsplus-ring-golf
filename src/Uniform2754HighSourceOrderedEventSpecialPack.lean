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

/-- Reflecting the site exchanges the two children and switches the next bit. -/
theorem packedKidMirror (D P W R d : ℕ) (hd : d < 2049) :
    kS' D P (rowFnP W R) d true =
      kS' D P (rowFnP W R) ((2049 - d) % 2049) false := by
  have h₀ : (2049 - ((2 * d + 0 + 2049 - 1) % 2049)) % 2049 =
      (2 * ((2049 - d) % 2049) + 1 + 2049 - 0) % 2049 := by omega
  have h₁ : (2049 - ((2 * d + 1 + 2049 - 1) % 2049)) % 2049 =
      (2 * ((2049 - d) % 2049) + 0 + 2049 - 0) % 2049 := by omega
  have hleft : rowFnP W R ((2 * d + 0 + 2049 - Bool.toNat true) % 2049) true =
      rowFnP W R ((2 * ((2049 - d) % 2049) + 1 + 2049 - Bool.toNat false) % 2049) false :=
    congrArg (pget W R) h₀
  have hright : rowFnP W R ((2 * d + 1 + 2049 - Bool.toNat true) % 2049) true =
      rowFnP W R ((2 * ((2049 - d) % 2049) + 0 + 2049 - Bool.toNat false) % 2049) false :=
    congrArg (pget W R) h₁
  unfold kS'
  rw [hleft, hright]
  exact Nat.mul_comm _ _

private theorem packedRowMirror (W R d : ℕ) (hd : d < 2049) (e : Bool) :
    rowFnP W R ((2049 - d) % 2049) (!e) = rowFnP W R d e := by
  have h : (2049 - ((2049 - d) % 2049)) % 2049 = d := by omega
  cases e with
  | false => exact congrArg (pget W R) h
  | true => rfl

/-- The first condition of `dateOK` for packed rows needs only the false next bit.
Both orientations are still checked at every site. -/
theorem packedFirst (D P W R V S : ℕ)
    (h : ∀ d, d < 2049 → ∀ e : Bool,
      kS' D P (rowFnP W R) d false ≤ D ^ 3 * (rowFnP V S d e + D)) :
    ∀ d, d < 2049 → ∀ e c : Bool,
      kS' D P (rowFnP W R) d c ≤ D ^ 3 * (rowFnP V S d e + D) := by
  intro d hd e c
  cases c with
  | false => exact h d hd e
  | true =>
    have hm := h ((2049 - d) % 2049) (Nat.mod_lt _ (by decide)) (!e)
    rw [packedRowMirror V S d hd e] at hm
    rw [packedKidMirror D P W R d hd]
    exact hm

#print axioms decodeC_small
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
