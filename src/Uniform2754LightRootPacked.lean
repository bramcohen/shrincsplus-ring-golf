import Uniform2754LightRootRead

/-! UNTESTED. Store the six packed matrices once for every load and width.
Each field can be verified independently against its source. -/
namespace Uniform2754.LightRootRead

structure Packed where
  low2 : Nat
  low3 : Nat
  high0 : Nat
  high1 : Nat
  high2 : Nat
  high3 : Nat

def Packed.select (P : Packed) (h : Bool) (t : Nat) :=
  if h then
    if t = 0 then P.high0 else if t = 1 then P.high1 else if t = 2 then P.high2 else P.high3
  else if t < 2 then 0 else if t = 2 then P.low2 else P.low3

def Packed.Valid (P : Packed) : Prop :=
  P.low2 = rootMatrix false 2 ∧ P.low3 = rootMatrix false 3 ∧
  P.high0 = rootMatrix true 0 ∧ P.high1 = rootMatrix true 1 ∧
  P.high2 = rootMatrix true 2 ∧ P.high3 = rootMatrix true 3

def Packed.read (P : Packed) (k s : Nat) (h : Bool) (t : Nat) :=
  shiftRead 512 (shiftRead 14848 (P.select h t) k) s

theorem Packed.read_eq {P : Packed} (ok : P.Valid) (k s : Nat) (h : Bool) (t : Nat)
    (ht : t < 4) (live : h = true ∨ 2 ≤ t) : P.read k s h t = rootRead k s h t := by
  have eq : P.select h t = rootMatrix h t := by
    obtain ⟨l2, l3, h0, h1, h2, h3⟩ := ok
    cases h
    · have two : t = 2 ∨ t = 3 := by
        simp at live
        omega
      rcases two with rfl | rfl
      · exact l2
      · exact l3
    · have four : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
      rcases four with rfl | rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
      · exact h3
  rw [Packed.read, eq, rootRead]

def computed : Packed :=
  ⟨rootMatrix false 2, rootMatrix false 3, rootMatrix true 0, rootMatrix true 1,
    rootMatrix true 2, rootMatrix true 3⟩

theorem computed_valid : computed.Valid := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms Packed.read_eq
end Uniform2754.LightRootRead
