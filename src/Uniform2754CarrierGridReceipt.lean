import Uniform2754CarrierGridWords

/-! A rank receipt keeps the payable words visible while hiding the
auxiliary numerators and digit bounds used to verify them. -/
namespace Uniform2754.CarrierGrid

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

def denom (r k d : Nat) := (16*r)^(k+d)*r*fact d

def Receipt (r k d : Nat) (p : Nat → Runs Point) (w : Nat → Nat) : Prop :=
  ∃ (u : Nat → Nat) (my : Nat),
    denom r k d * my ≤ 2^1664-1 ∧
    check 1663 k d (2^464) (denom r k d) (2^1084-1) my p u
      (fun m => prices (k+d+1) (w m)) = true

theorem receipt {r k d c my : Nat} {p : Nat → Runs Point} {u w : Nat → Nat}
    (cost : c = denom r k d) (space : c * my ≤ 2^1664-1)
    (ok : check 1663 k d (2^464) c (2^1084-1) my p u
      (fun m => prices (k+d+1) (w m)) = true) : Receipt r k d p w := by
  subst c
  exact ⟨u,my,space,ok⟩

#print axioms receipt
end Uniform2754.CarrierGrid
