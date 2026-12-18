namespace RadiusMini
set_option maxHeartbeats 16000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 100000
structure Group where
  n : Nat
  enter : Nat
  unit : Nat
  age : Nat
  lane : Nat

def pack (b R : Nat) (cs : List Group) :=
  (cs.map fun c => (c.enter*R^c.lane + (c.unit*R^(b+c.age) + 1))^c.n).prod

def radix := 2^128

def cold : List Group :=
  [⟨10,1,1,0,1⟩,⟨5,1,2,0,1⟩,⟨1,1,4,0,1⟩,⟨1,1,8,0,1⟩,
   ⟨9,2,2,0,1⟩,⟨1,4,4,0,1⟩,⟨1,8,8,0,1⟩]
def hot : List Group := [⟨27,2,2,1,1⟩,⟨1,4,4,1,1⟩]

def limb (R x i : Nat) := x / R^i % R
theorem cold28 : pack 29 1 cold < radix ∧
    limb radix (pack 29 radix cold) 265 = 80717418211620 := by decide +kernel
theorem hot28 : pack 28 1 hot < radix ∧
    limb radix (pack 28 radix hot) 265 = 321131350425600 := by decide +kernel

#print axioms cold28
#print axioms hot28
end RadiusMini

