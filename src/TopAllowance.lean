import TopDeepGrid

/-! Prefix prices for the honest HT3 scan. A nonempty sheet is a
minimum of lines. Both coefficients use the root's scale of 2^64. -/
namespace Uniform2752.Top.Allowance
open RootRead
set_option autoImplicit false

abbrev Sheet := List (ℕ × ℕ)

def cost : Sheet → ℕ → ℕ
  | [], _ => 0
  | [(a,b)], t => a+b*t
  | (a,b)::p::ps, t => min (a+b*t) (cost (p::ps) t)

noncomputable def value (L : Sheet) (t : ℕ) : ℝ := (cost L t : ℝ)/scale

end Uniform2752.Top.Allowance

namespace Uniform2752.Top.Allowance
open RootRead Reuse
set_option autoImplicit false

abbrev Data := List (ℕ × ℕ × ℕ)
def sheet (d : Data) : Sheet := d.map fun p => (p.1,p.2.1)
def full (p : Trees.Shape) (t : ℕ) := power 6 Child.Deep.unitPrice (TreeCost.bound p t)
def work (L R : ℕ → ℕ) (i : ℕ) :=
  up (scale+1) (up (power 12 Child.Deep.unitPrice i) (up (L ((i+1)/2)) (R (i/2))))

def toll (m n k : ℕ) := (gap m n k).toNat * scale / m^(n+1) + 1

def slack (m a b : ℕ) (W : ℕ → ℕ) (i : ℕ) :=
  min 26 ((a*m+b*pairs i-W i*m)/(m*b))

def fee (m C a b : ℕ) (W : ℕ → ℕ) (i : ℕ) :=
  let k := slack m a b W i
  if k = 26 then toll m C 26 else toll m (i/2) k

def totalFee (m C a b : ℕ) (W : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => totalFee m C a b W i + fee m C a b W (i+1)

def fits (m a b : ℕ) (W : ℕ → ℕ) : ℕ → Bool
  | 0 => Nat.ble (W 0) a
  | i+1 => Nat.ble (W (i+1)*m) (a*m+b*pairs (i+1)) && fits m a b W i

def verify (m C : ℕ) (W : ℕ → ℕ) : Data → Bool
  | [] => true
  | (u,b,a)::ds => Nat.ble (W 0) u && fits m a b W (C+C) &&
    Nat.ble (a*scale+b*totalFee m C a b W (C+C)) ((u+b)*scale) && verify m C W ds

end Uniform2752.Top.Allowance
