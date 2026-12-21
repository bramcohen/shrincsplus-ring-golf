import Uniform2754CarrierSlotBatch

/-! Evaluate slot certificates without importing the physical histories.
The first quota and slot position determine every later quota. -/
namespace Uniform2754.CarrierSlot.Machine
noncomputable section

abbrev Choice := ℕ → ℕ → ℕ → Option ℕ

def ceiling (s d : ℕ) := if s+d+1 ≤ 34 then 8 else 7

def ticks (i k : ℕ) : Ticks :=
  if k=0 then ⟨1,if i+1=36 then 2 else 1⟩
  else ⟨1+2^k,3*2^(k-1+(if i+1≤34 then 0 else if i+1=35 then 1 else 2))⟩

def rate (s d k : ℕ) : Rate :=
  let a := min k 7
  let x := ticks (s+d) a
  ⟨decide (d+1+a+1 ≤ 4 ∨ a=0), (x.used : ℚ) / 512, x.plain⟩

def finish (p : Choice) (j r g : ℕ) : Option ℕ :=
  if g=0 then some 0 else if r=0 then some ((p j r g).getD 0) else p j r g

def rule (q s d : ℕ) (p : Choice) : Rule :=
  ⟨ceiling s d,fun j => 2^(9-j)-2^(9-ceiling s d),rate s d,finish p,q⟩

def goal (s d g a : ℕ) := g - a*(2^(d+1)-2^(9-ceiling s d))

def Certified (q s d g H : ℕ) (p : Choice) (w : ℕ → List ℕ) : Prop :=
  ∀ a ≤ H, Packed.test (rule q s d p) (ticks (s+d)) (goal s d g a) (H-a) (w a) = true

theorem certified {q s d g H : ℕ} {p : Choice} {w : ℕ → List ℕ} {xs : List Packed.Job}
    (h : Packed.batch (rule q s d p) (ticks (s+d)) xs = true)
    (ok : Packed.covered xs H (goal s d g) w = true) : Certified q s d g H p w :=
  Packed.covered_test h ok

#print axioms certified
end
end Uniform2754.CarrierSlot.Machine
