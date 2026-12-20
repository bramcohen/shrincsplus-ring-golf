import Uniform2754HighSourceOrderedEventOrdEarlyCarry

/-! A missing child or missing flag reads as false. A terminal
occurrence can omit the child test because the flag counter enforces
the terminal condition. -/
namespace Uniform2754.EarlyReplay
open Table Digit

namespace Gate

def get (u : Env) : Option Nat → Bool
  | none => false
  | some i => bit u i == 1

def matchesBit (l : Scope) (u : Env) (i : Option Nat) (b : Bool) : Prop :=
  (∀ j, i = some j → (j,false) ∈ l) ∧ get u i = b

theorem agrees {l : Scope} {u w : Env} {i : Option Nat} {b : Bool}
    (h : matchesBit l u i b) (he : ∀ j t, (j,t) ∈ l → w j = u j) :
    get w i = b := by
  rw [← h.2]
  cases i with
  | none => rfl
  | some i => simp only [get,bit,he i false (h.1 i rfl)]

structure Node where
  used : Nat
  left : Option Nat
  right : Option Nat
  flag : Option Nat
  terminal : Bool
  scope : Scope

def value (s e : Nat) (n : Node) (u : Env) : Nat :=
  let y := get u (some n.used)
  let z := (get u n.left || get u n.right || (get u n.flag && y))
  if n.terminal || (z == y) then (if y then e else s) else 0

def table (s e : Nat) (n : Node) : Table :=
  build (value s e n) n.scope (fun _ => low)

theorem evaluate (s e : Nat) (n : Node) (u : Env) {y a b f : Bool}
    (ha : admissible u n.scope) (hy : matchesBit n.scope u (some n.used) y)
    (hl : matchesBit n.scope u n.left a) (hr : matchesBit n.scope u n.right b)
    (hf : matchesBit n.scope u n.flag f)
    (hok : n.terminal = true ∨ (y = true ↔ a = true ∨ b = true ∨ f = true ∧ y = true)) :
    read u (table s e n) = if y then e else s := by
  have hv (w : Env) (he : ∀ j t, (j,t) ∈ n.scope → w j = u j) :
      value s e n w = if y then e else s := by
    have hz : (n.terminal || ((a || b || (f && y)) == y)) = true := by
      cases h : n.terminal <;> cases y <;> cases a <;> cases b <;> cases f <;> simp_all
    simp only [value,agrees hy he,agrees hl he,agrees hr he,agrees hf he,hz,if_true]
  unfold table
  rw [compile_read _ _ _ _ ha (fun w h => (hv w h).trans (hv u (by simp)).symm)]
  exact hv u (by simp)

#print axioms evaluate
end Gate
end Uniform2754.EarlyReplay
