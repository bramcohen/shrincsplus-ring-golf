import Uniform2752InteriorBandFlagWord
import Uniform2752InteriorBandScalar

/-! Four flag masks and their intersections. See InteriorSlotCost2752.md. -/
namespace Uniform2752InteriorBandRates.Word
set_option autoImplicit false

inductive Tag where
  | full | first | second | third

def tag (b i : Nat) : Tag :=
  let d := Nat.sub b i
  if Nat.beq d 1 then .first else if Nat.beq d 2 then .second
  else if Nat.beq d 3 then .third else .full

def lit : Tag → Nat
  | .full => 0x1000000000001000000000001000000000001000000000001000000000001000000000001000000000001
  | .first => 0x1000000000000000000000001000000000000000000000001000000000000000000000001000000000000
  | .second => 0x1000000000001000000000000000000000000000000000001000000000001000000000000000000000000
  | .third => 0x1000000000001000000000001000000000001000000000000000000000000000000000000000000000000

def onFlag : Tag → Nat → Bool
  | .full, _ => true
  | .first, f => !decide (f%2 = 0)
  | .second, f => !decide (f/2%2 = 0)
  | .third, f => !decide (f/4%2 = 0)

theorem tag_eq (b i f : Nat) : onFlag (tag b i) f = Cache.active b f i := by
  rw [Cache.active_eq]
  simp only [tag,Nat.beq_eq]
  change onFlag (if b-i = 1 then _ else if b-i = 2 then _ else if b-i = 3 then _ else _) f = _
  unfold Cache.enabled
  split
  · rename_i h
    simp [show i < b by omega,h,onFlag]
  split
  · rename_i h
    simp [show i < b by omega,h,onFlag]
  split
  · rename_i h
    simp [show i < b by omega,h,onFlag]
  · split
    · omega
    · rfl

theorem lit_eq (t : Tag) : lit t = encode 8 (fun f => (onFlag t f).toNat) := by
  cases t <;> decide +kernel

theorem inter_eq (t u : Tag) : Nat.land (lit t) (lit u) =
    encode 8 (fun f => (onFlag t f && onFlag u f).toNat) := by
  cases t <;> cases u <;> decide +kernel

def gate (b i x : Nat) := Nat.mul x (lit (tag b i))

theorem gate_eq (b i x : Nat) : gate b i x =
    encode 8 (fun f => if Cache.active b f i then x else 0) := by
  change x * lit (tag b i) = _
  rw [lit_eq,times]
  apply congrArg (encode 8)
  funext f
  rw [tag_eq]
  cases Cache.active b f i <;> simp

def select (b i j x y z : Nat) :=
  let a := lit (tag b i)
  let c := lit (tag b j)
  let d := Nat.land a c
  Nat.add (Nat.add (Nat.mul x (Nat.sub a d)) (Nat.mul y (Nat.sub c d))) (Nat.mul z d)

theorem select_eq (b i j x y z : Nat) :
    select b i j x y z = encode 8 (fun f =>
      if Cache.active b f i then (if Cache.active b f j then z else x)
      else if Cache.active b f j then y else 0) := by
  let a := tag b i
  let c := tag b j
  let d := fun f => (onFlag a f && onFlag c f).toNat
  have ha (f : Nat) : d f ≤ (onFlag a f).toNat := by
    unfold d
    cases onFlag a f <;> cases onFlag c f <;> decide
  have hc (f : Nat) : d f ≤ (onFlag c f).toNat := by
    unfold d
    cases onFlag a f <;> cases onFlag c f <;> decide
  change x*(lit a - Nat.land (lit a) (lit c)) + y*(lit c - Nat.land (lit a) (lit c)) +
    z*Nat.land (lit a) (lit c) = _
  rw [inter_eq,lit_eq,lit_eq,minus _ _ _ ha,minus _ _ _ hc,times,times,times,plus,plus]
  apply congrArg (encode 8)
  funext f
  simp only [d,a,c,tag_eq]
  cases Cache.active b f i <;> cases Cache.active b f j <;> simp

#print axioms gate_eq
#print axioms select_eq
end Uniform2752InteriorBandRates.Word
