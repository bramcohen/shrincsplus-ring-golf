import Uniform2754HighSourceOrderedEventOrdEarlyCompile

/-! The terminal counter is binary at every step because its total
is a single flag. Each addition can therefore use a three-bit table. -/
namespace Uniform2754.EarlyReplay
open Table Digit

def digit : Bool → Digit
  | false => low
  | true => mid

def bit (u : Env) (i : Nat) : Nat :=
  match u i with
  | low => 0
  | mid => 1
  | high => 2

theorem bit_digit {u : Env} {i : Nat} {b : Bool} (h : u i = digit b) :
    bit u i = b.toNat := by
  cases b <;> simp [bit,h,digit]

def addTable (s x y z : Nat) (l : Scope) : Table :=
  build (fun v => if bit v z = bit v x + bit v y then s else 0) l (fun _ => low)

theorem read_add (s x y z : Nat) (l : Scope) (u : Env)
    (ha : admissible u l) (hx : (x,false) ∈ l) (hy : (y,false) ∈ l) (hz : (z,false) ∈ l)
    (he : bit u z = bit u x + bit u y) :
    read u (addTable s x y z l) = s := by
  unfold addTable
  rw [compile_read _ _ _ _ ha, if_pos he]
  intro w hw
  simp only [bit,hw x false hx,hw y false hy,hw z false hz]
  rfl

namespace Counter

def total (xs : List Bool) := (xs.map Bool.toNat).sum

def valid (flag a : Bool) : List Bool → Prop
  | [] => a = flag
  | x::xs => (a || x).toNat = a.toNat + x.toNat ∧ valid flag (a || x) xs

theorem chain (flag a : Bool) (xs : List Bool)
    (h : a.toNat + total xs = flag.toNat) : valid flag a xs := by
  induction xs generalizing a with
  | nil => cases a <;> cases flag <;> simp_all [valid,total]
  | cons x xs ih =>
    have he : a.toNat + (x.toNat + total xs) = flag.toNat := h
    have hb : flag.toNat ≤ 1 := by cases flag <;> decide
    have ha : (a || x).toNat = a.toNat + x.toNat := by
      cases a <;> cases x <;> simp_all <;> omega
    exact ⟨ha, ih _ (by rw [ha,Nat.add_assoc]; exact he)⟩

#print axioms chain
#print axioms read_add
end Counter
end Uniform2754.EarlyReplay
