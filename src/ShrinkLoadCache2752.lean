import ShrinkLoad2752

/-! Shrink2752.md, Load candidate with seven lanes. -/
namespace Alias29.Integer.ShrinkLoad2752
set_option autoImplicit false

abbrev Cache := Array (Array Nat)

def buildCache (u q : Nat) : Cache := Id.run do
  if u != 16 || q < 16 || 21 < q then return #[]
  let mut cache : Cache := Array.replicate 21296 #[]
  for j in [2,3,4,5] do
    for z in [:if j ≥ 3 then 11 else 1] do
      for y in [:11-z] do
        for r in [:11-y-z] do
          for tz in [:min z 1+1] do
            for ty in [:min y 1+1] do
              let key := address r y z ty tz (bucket j)
              let row := triangle (q-r-y-z) y z ty tz (num u j) (den u j)
              cache := cache.set! key row
  return cache

def reader (cache : Cache) (u q j r y z ty tz : Nat) : Nat → Nat → Nat :=
  let key := address r y z ty tz (bucket j)
  let row := cache[key]?.getD #[]
  if row.size = 7 then fun a c => takeLane row[a]! c
  else coef (poly (q-r-y-z) y z ty tz (num u j) (den u j))

theorem empty_reader (u q j k x y z ty tz : Nat) :
    reader #[] u q j (k+x) y z ty tz =
      coef (poly (q-k-x-y-z) y z ty tz (num u j) (den u j)) := by
  simp [reader, Nat.sub_sub]

#print axioms empty_reader
end Alias29.Integer.ShrinkLoad2752
