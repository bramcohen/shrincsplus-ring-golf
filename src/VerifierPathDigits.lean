import VerifierImageData

/-! Arithmetic of the verifier's path slots, excluding the final HT3
join and leaf carries. Only the low 120 bits have matching residues.
For a power of two the whole-node quotient still works. For other
moduli the radix-131 digit is kept separate, as in splitPath. -/

namespace Alias29.U2752.Verifier
set_option autoImplicit false
set_option maxRecDepth 5000

def pathQuotient (m x : Nat) : Nat :=
  if m &&& (m-1) = 0 then x / m else 131 * (x % 2^120 / m) + x / 2^120

def recover (m q current : Nat) : Nat :=
  if m &&& (m-1) = 0 then m*q + current % m
  else m * (q / 131) + current % 2^120 % m + (q % 131) * 2^120

theorem path_moduli : ∀ k : Fin 4, ∀ m ∈ moduli k.val,
    0 < m ∧ m ≤ 512 ∧ (m &&& (m-1) = 0 → m ∣ 2^120) ∧
    pathRadix m = (if m = 131 then 65537 else (8585216 + m - 1) / m) := by
  decide +kernel

private theorem ceiling (n m : Nat) (hm : 0 < m) :
    n ≤ m * ((n + m - 1) / m) := by
  have eq := Nat.mod_add_div (n + m - 1) m
  have bound := Nat.mod_lt (n + m - 1) hm
  omega

/-- The digit fits in the low strip and its table entry. Recovering
from a matched node gives the entire sibling, including its high digit. -/
theorem path_roundtrip (k : Fin 4) {m x current : Nat} (used : m ∈ moduli k.val)
    (hx : x < 131 * 2^120) (label : current % 2^120 % m = x % 2^120 % m) :
    pathQuotient m x < 2^104 * pathRadix m ∧ recover m (pathQuotient m x) current = x := by
  obtain ⟨hm, _, dvd, _⟩ := path_moduli k m used
  let q := (2^120 + m - 1) / m
  have size : 2^120 ≤ m*q := ceiling _ _ hm
  have room : 131*q ≤ 2^104 * pathRadix m := ceiling (131*q) _ (by decide)
  have digit : x / 2^120 < 131 := (Nat.div_lt_iff_lt_mul (by decide)).mpr hx
  unfold recover pathQuotient
  split
  · rename_i yes
    have e := dvd yes
    rw [Nat.mod_mod_of_dvd _ e, Nat.mod_mod_of_dvd _ e] at label
    refine ⟨lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul hm).mpr ?_) room, ?_⟩
    · calc
        x < 131 * 2^120 := hx
        _ ≤ 131 * (m*q) := Nat.mul_le_mul_left _ size
        _ = 131*q*m := by rw [Nat.mul_comm m q, Nat.mul_assoc]
    · rw [label, Nat.add_comm, Nat.mod_add_div]
  · have lo : x % 2^120 / m < q :=
      (Nat.div_lt_iff_lt_mul hm).mpr (by
        rw [Nat.mul_comm q m]
        exact lt_of_lt_of_le (Nat.mod_lt _ (by decide)) size)
    refine ⟨by omega, ?_⟩
    rw [Nat.mul_add_div (by decide : 0 < 131), Nat.div_eq_of_lt digit,
      Nat.mul_add_mod, Nat.mod_eq_of_lt digit, label, Nat.add_zero,
      Nat.add_comm (m * _), Nat.mod_add_div, Nat.mul_comm _ (2^120), Nat.mod_add_div]

/-- A concrete terminal digit outside a radix of 65536. It is a
legitimate node and can use its own low residue as matching label. -/
theorem last_group :
    pathRadix 131 = 65537 ∧
    65536 * 2^104 ≤ pathQuotient 131 (131*2^120 - 1) ∧
    pathQuotient 131 (131*2^120 - 1) < 65537 * 2^104 := by decide +kernel

def highProduct (k : Fin 4) :=
  ((List.range 143).map fun j => (fixed (j+1)).getD 0 0).prod *
    ((moduli k.val).map pathRadix).prod

set_option exponentiation.threshold 25000 in
set_option maxHeartbeats 2000000 in
/-- The first field is the 92-bit salt, of high radix one. All four
depth cases fit in the same 2,549 plus 203 bytes after the adjustment. -/
theorem capacity :
    92 + ((List.range 143).map fun j => (fixed (j+1)).getD 2 0).sum + 36*104 = 2549*8 ∧
    ∀ k : Fin 4, 256^202 < highProduct k ∧ highProduct k ≤ 256^203 := by
  decide +kernel

#print axioms path_moduli
#print axioms path_roundtrip
#print axioms last_group
#print axioms capacity
end Alias29.U2752.Verifier
