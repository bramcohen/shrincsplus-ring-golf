import ShrinkMaskColumns2752

namespace Alias29.PairLite.Tape.P1.MaskColumns

structure Cache where
  entries : Array Nat
  size : entries.size = 729
  fallback : Nat → Nat → Nat → Nat

def materialize (C : Nat → Nat → Nat → Nat) : Cache :=
  ⟨Array.ofFn (fun i : Fin 729 => C (i.val/81) (i.val/9%9) (i.val%9)),
    Array.size_ofFn, C⟩

def Cache.read (a : Cache) (x y z : Nat) : Nat :=
  if h : x < 9 ∧ y < 9 ∧ z < 9 then
    a.entries[81*x+9*y+z]'(by rw [a.size]; omega)
  else a.fallback x y z

theorem read_materialize (C : Nat → Nat → Nat → Nat) :
    (materialize C).read = C := by
  funext x y z
  unfold Cache.read
  split
  · rename_i h
    have h1 : (81*x+9*y+z)/81 = x := by omega
    have h2 : (81*x+9*y+z)/9%9 = y := by omega
    have h3 : (81*x+9*y+z)%9 = z := by omega
    simp only [materialize, Array.getElem_ofFn, h1, h2, h3]
  · rfl
#print axioms read_materialize

def staged (q mask : Nat) (B : Rates) : Rates :=
  let a := materialize (offers mask B)
  let v := enormous B q
  layer q B a.read v

theorem staged_eq (q mask : Nat) (B : Rates) :
    staged q mask B = layer q B (offers mask B) (enormous B q) := by
  simp only [staged, read_materialize]
#print axioms staged_eq

end Alias29.PairLite.Tape.P1.MaskColumns
