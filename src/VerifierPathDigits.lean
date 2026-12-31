import VerifierImageData
namespace Alias29.U2752.Verifier
set_option autoImplicit false
set_option maxRecDepth 5000
def recover (m q current : Nat) : Nat :=
 if m &&& (m-1) = 0 then m*q + current % m
 else m * (q / 131) + current % 2^120 % m + (q % 131) * 2^120
theorem path_moduli : ∀ k : Fin 4, ∀ m ∈ moduli k.val,
  0 < m ∧ m ≤ 512 ∧ (m &&& (m-1) = 0 → m ∣ 2^120) ∧
  pathRadix m = (if m = 131 then 65537 else (8585216 + m - 1) / m) := by
 decide +kernel
def highProduct (k : Fin 4) :=
 ((List.range 143).map fun j => (fixed (j+1)).getD 0 0).prod *
  ((moduli k.val).map pathRadix).prod
set_option exponentiation.threshold 25000 in
set_option maxHeartbeats 2000000 in
theorem capacity :
  92 + ((List.range 143).map fun j => (fixed (j+1)).getD 2 0).sum + 36*104 = 2549*8 ∧
  ∀ k : Fin 4, 256^202 < highProduct k ∧ highProduct k ≤ 256^203 := by
 decide +kernel
#print axioms path_moduli
#print axioms capacity
end Alias29.U2752.Verifier
