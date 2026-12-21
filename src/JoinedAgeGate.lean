import Init

/-! The arrival word uses a window-dependent radix, one larger than the total mass. -/
namespace JoinedAge.Gate

def rate (age slot tag : Nat) : Nat :=
  if age ≤ 1 then 0
  else if age = 2 then (if slot < 2 ∧ tag ≠ 4 then 0 else 2*tag)
  else if age = 3 then (if slot < 2 then 2*tag else 2)
  else 1

def band (tag count : Nat) (f : Nat → Nat) :=
  let t := if tag = 3 then 2 else tag
  let used := min t count
  let high := if t = 2 then 1 else 0
  f 1 ^ (count-used) * (f 2 ^ (used-high) * f 4 ^ high)

def mass (D num q k x y z b t E L : Nat) :=
  let adjusted := fun a c => if (a=2 ∧ b=3 ∨ a=3 ∧ t=3) ∧ c=2 then 1 else c
  let part := fun a c => 1 + rate a 0 (adjusted a c) * (D/4096) * E +
    rate a 2 (adjusted a c) * (D/4096) * L
  band b y (part 2) * band t z (part 3) * (1 + num*E + num*L)^(q-k-x-y-z)

def base (D num q k x y z b t : Nat) := 1 + mass D num q k x y z b t 1 1

def word (D num q k x y z b t j : Nat) :=
  let r := base D num q k x y z b t
  (mass D num q k x y z b t r (r^(q+1)) / r^j) % r

theorem word_lt (D num q k x y z b t j : Nat) :
    word D num q k x y z b t j < base D num q k x y z b t :=
  Nat.mod_lt _ (by unfold base; omega)

end JoinedAge.Gate
