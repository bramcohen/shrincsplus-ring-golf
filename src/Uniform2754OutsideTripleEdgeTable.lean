import Mathlib.Tactic.Eval
import Uniform2754OutsideTripleEdgePhysical
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
open Finset Repair
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Proposal

def amount (d : ℕ) := if d ≤ 31 then 12^d*13^(36-d) else 0

def bill (b word : ℕ) : ℕ :=
  let price := fun (i : ℕ) =>
    let t := 2^(9-i)
    let lo := (b+t)/(2*t)
    let hi := min (2^i) ((b+31+t)/(2*t))
    ((List.range' lo (hi+1-lo)).map fun x =>
      let j := min 1024 ((2*x+1)*t)
      let v := (word >>> (171*(j-b-1))) % 2^171
      amount ((2*x-1)*t-b) * v).sum
  2^170 * amount (1024-b) * 2048^2 + 20500 * ((List.range' 4 6).map price).sum

def prepend (word i : ℕ) : ℕ :=
  let D : ℕ := 13^36 * 2048^2
  (word <<< 171) + (bill (1023-i) word + D - 1) / D

def packed : ℕ := eval% (List.range 1024).foldl prepend (2^170)

theorem ceiling_pay (P D : ℕ) (h : 0 < D) :
    P ≤ D * ((P + D - 1) / D) := by
  have e := Nat.mod_add_div (P + D - 1) D
  have r := Nat.mod_lt (P + D - 1) h
  omega

#print axioms ceiling_pay
end Proposal

noncomputable section
def block (i : ℕ) : ℕ :=
  if i < 32 then (Proposal.packed >>> (5472*i)) % (1 <<< 5472) else 0

def base : ℕ := 2^170
def value (b : ℕ) := if b=1024 then base else ((block (b/32)) >>> (171*(b%32))) % 2^171

theorem price_zero : value 0 = 1001573581218878 := by decide +kernel
#print axioms price_zero

def coeff (d : ℕ) := if d ≤ 31 then 12^d*13^(36-d) else 0
def idx (b i : ℕ) := (b + 2^(9-i))/(2*2^(9-i))
def menu (b : ℕ) : List Token := (List.range' 4 6).flatMap fun i =>
  (List.range' (idx b i) (min (2^i) (idx (b+31) i)+1-idx b i)).map fun x => (i,x)
def due (b : ℕ) (e : Token) := coeff (skip b e) * value (nextPos e)
def checkRow (b : ℕ) := base * coeff (1024-b) * 2048^2 + 20500 * ((menu b).map (due b)).sum
  ≤ 13^36 * 2048^2 * value b
instance (b : ℕ) : Decidable (checkRow b) := by unfold checkRow; infer_instance
theorem chunk0 : ∀ b : Fin 32, checkRow (0+b.val) := by decide +kernel
theorem chunk1 : ∀ b : Fin 32, checkRow (32+b.val) := by decide +kernel
theorem chunk2 : ∀ b : Fin 32, checkRow (64+b.val) := by decide +kernel
theorem chunk3 : ∀ b : Fin 32, checkRow (96+b.val) := by decide +kernel
theorem chunk4 : ∀ b : Fin 32, checkRow (128+b.val) := by decide +kernel
theorem chunk5 : ∀ b : Fin 32, checkRow (160+b.val) := by decide +kernel
theorem chunk6 : ∀ b : Fin 32, checkRow (192+b.val) := by decide +kernel
theorem chunk7 : ∀ b : Fin 32, checkRow (224+b.val) := by decide +kernel
theorem chunk8 : ∀ b : Fin 32, checkRow (256+b.val) := by decide +kernel
theorem chunk9 : ∀ b : Fin 32, checkRow (288+b.val) := by decide +kernel
theorem chunk10 : ∀ b : Fin 32, checkRow (320+b.val) := by decide +kernel
theorem chunk11 : ∀ b : Fin 32, checkRow (352+b.val) := by decide +kernel
theorem chunk12 : ∀ b : Fin 32, checkRow (384+b.val) := by decide +kernel
theorem chunk13 : ∀ b : Fin 32, checkRow (416+b.val) := by decide +kernel
theorem chunk14 : ∀ b : Fin 32, checkRow (448+b.val) := by decide +kernel
theorem chunk15 : ∀ b : Fin 32, checkRow (480+b.val) := by decide +kernel
theorem chunk16 : ∀ b : Fin 32, checkRow (512+b.val) := by decide +kernel
theorem chunk17 : ∀ b : Fin 32, checkRow (544+b.val) := by decide +kernel
theorem chunk18 : ∀ b : Fin 32, checkRow (576+b.val) := by decide +kernel
theorem chunk19 : ∀ b : Fin 32, checkRow (608+b.val) := by decide +kernel
theorem chunk20 : ∀ b : Fin 32, checkRow (640+b.val) := by decide +kernel
theorem chunk21 : ∀ b : Fin 32, checkRow (672+b.val) := by decide +kernel
theorem chunk22 : ∀ b : Fin 32, checkRow (704+b.val) := by decide +kernel
theorem chunk23 : ∀ b : Fin 32, checkRow (736+b.val) := by decide +kernel
theorem chunk24 : ∀ b : Fin 32, checkRow (768+b.val) := by decide +kernel
theorem chunk25 : ∀ b : Fin 32, checkRow (800+b.val) := by decide +kernel
theorem chunk26 : ∀ b : Fin 32, checkRow (832+b.val) := by decide +kernel
theorem chunk27 : ∀ b : Fin 32, checkRow (864+b.val) := by decide +kernel
theorem chunk28 : ∀ b : Fin 32, checkRow (896+b.val) := by decide +kernel
theorem chunk29 : ∀ b : Fin 32, checkRow (928+b.val) := by decide +kernel
theorem chunk30 : ∀ b : Fin 32, checkRow (960+b.val) := by decide +kernel
theorem chunk31 : ∀ b : Fin 32, checkRow (992+b.val) := by decide +kernel
#print axioms chunk0
#print axioms chunk1
#print axioms chunk2
#print axioms chunk3
#print axioms chunk4
#print axioms chunk5
#print axioms chunk6
#print axioms chunk7
#print axioms chunk8
#print axioms chunk9
#print axioms chunk10
#print axioms chunk11
#print axioms chunk12
#print axioms chunk13
#print axioms chunk14
#print axioms chunk15
#print axioms chunk16
#print axioms chunk17
#print axioms chunk18
#print axioms chunk19
#print axioms chunk20
#print axioms chunk21
#print axioms chunk22
#print axioms chunk23
#print axioms chunk24
#print axioms chunk25
#print axioms chunk26
#print axioms chunk27
#print axioms chunk28
#print axioms chunk29
#print axioms chunk30
#print axioms chunk31
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
