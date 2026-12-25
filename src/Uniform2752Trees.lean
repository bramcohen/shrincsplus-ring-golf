import Uniform2752JoinTails

/-! The three lower trees of the 2,752 candidate as shapes, with the numbers counted from the
shape (not assumed), and the link to the join certificates.

The 2,753 route is `Levels.first / middle / last` with `Cert` (private `Uniform2753Levels`,
`Uniform2753Compact`): a binary tree whose nodes are `full` joins (modulus `1`, no probabilistic
charge, the condition is `t ≤ n * n`, NON-strict) and `level` joins (a modulus and the
probabilistic certificate of the depth).  The counts `255 / 247 / 255` (charged joins, `scarcity`)
and `511 / 991 / 511` (all joins, `groups`) of `Installed.charges / groups` are recomputed here
for the candidate caps.

The caps are data: the leaves and the `full` widths below, and the moduli and widths of
`Uniform2752.JoinTails` (`moduli`, `widths`, the certificates `pairHT{i}_{d}` of
`Uniform2752CapsHT0/1/2`).  The HT1 short branch is `full base 81` with `base = full (leaf 3) 9`:
`81 ≤ 9 * 9` and `9 ≤ 3 * 3` hold with equality.

What is NOT here: the probabilistic `Cert`/`Step` of the private tree (its events are those of
`Uniform2752JoinTails.Fixed`/`Cover`, PR 75), the tables of the price (`lev`, `rowsOK`,
`approved`) and the candidate `Tariff.fee` (46315, 52760, 47313 as data of the independent
reader): they stay parameters until the candidate tables exist in Lean form. -/
namespace Uniform2752.Trees
open ShrincsGolfCandidate.Match
set_option autoImplicit false

/-- A join `join m n t a b`: modulus `m`, child width `n`, output width (cap) `t`. -/
inductive Shape where
  | leaf (n : ℕ)
  | join (m n t : ℕ) (a b : Shape)

namespace Shape

def out : Shape → ℕ
  | leaf n => n
  | join _ _ t _ _ => t

/-- The charged joins: those with a modulus other than `1`. -/
def scarcity : Shape → ℕ
  | leaf _ => 0
  | join m _ _ a b => a.scarcity + b.scarcity + (if m = 1 then 0 else 1)

def groups : Shape → ℕ
  | leaf _ => 0
  | join _ _ _ a b => a.groups + b.groups + 1

/-- `(modulus, child width, output width)` of the charged joins. -/
def levels : Shape → List (ℕ × ℕ × ℕ)
  | leaf _ => []
  | join m n t a b => (if m = 1 then [] else [(m, n, t)]) ++ a.levels ++ b.levels

/-- Well formed: children of the stated width, the width bound of the 2,753 `merge`, and for a
`full` join (modulus `1`) the cardinality condition `t ≤ n * n`. -/
def valid : Shape → Bool
  | leaf n => decide (0 < n)
  | join m n t a b =>
    decide (0 < m) && (a.out == n) && (b.out == n) && decide (n ≤ 10988) &&
      (decide (m ≠ 1) || decide (t ≤ n * n)) && a.valid && b.valid

end Shape

open Shape

/-- A join of a shape with itself at modulus `1`. -/
def full (p : Shape) (t : ℕ) : Shape := .join 1 p.out t p p

/-- A charged join of `p` and `q` (default `p`). -/
def level (p : Shape) (m t : ℕ) (q : Shape := p) : Shape := .join m p.out t p q

def ht0 : Shape :=
  let a := full (.leaf 8) 64
  let b := level a 16 74
  let c := level b 16 129
  let d := level c 32 293
  let e := level d 128 448
  let f := level e 128 1214
  let g := level f 512 2430
  let h := level g 512 10611
  level h 124 898520

def ht1 : Shape :=
  let base := full (.leaf 3) 9
  let a := full base 69
  let b := level a 16 81
  let next := fun p : Shape => level (level (level p 17 140) 32 344) 131 627
  let c := next b
  let short := next (full base 81)
  let d := level c 256 1185
  let e := level d 512 2283
  let f := level e 512 9270
  let g := level c 256 1185 short
  let h := level d 512 2283 g
  level f 78 1090041 (level e 512 9270 h)

def ht2 : Shape :=
  let a := full (.leaf 8) 64
  let b := level a 8 105
  let c := level b 32 135
  let d := level c 32 293
  let e := level d 120 458
  let f := level e 128 1237
  let g := level f 512 2482
  let h := level g 512 10988
  level h 90 1328199

def ht : Fin 3 → Shape
  | 0 => ht0
  | 1 => ht1
  | 2 => ht2

def charges : Fin 3 → ℕ
  | 0 => 255
  | 1 => 247
  | 2 => 255

def groupCount : Fin 3 → ℕ
  | 0 => 511
  | 1 => 991
  | 2 => 511

/-- The candidate trees are well formed, with the output widths of the offers. -/
theorem valid_ht : ∀ i : Fin 3, (ht i).valid = true := by decide +kernel

theorem out_ht : ∀ i : Fin 3, (ht i).out = (JoinTails.widths i).get 0 := by decide +kernel

/-- The counts, recomputed from the shapes. -/
theorem counts : ∀ i : Fin 3, (ht i).scarcity = charges i ∧ (ht i).groups = groupCount i := by
  decide +kernel

/-- Every charged join of the candidate trees is one of the eight certificates of its tree. -/
theorem levels_certified : ∀ i : Fin 3, ∀ x ∈ (ht i).levels, ∃ d : Fin 8,
    x = ((JoinTails.moduli i).get d, (JoinTails.widths i).get d.succ,
      (JoinTails.widths i).get d.castSucc) := by
  decide +kernel

/-- The probabilistic bound of every charged join of the candidate trees. -/
theorem charge_bound (i : Fin 3) (x : ℕ × ℕ × ℕ) (hx : x ∈ (ht i).levels) :
    pT (Fin x.1) x.2.1 x.2.1 x.2.2 ≤ 1023 / 2 ^ (JoinTails.exponent i + 10) := by
  obtain ⟨d, rfl⟩ := levels_certified i x hx
  exact JoinTails.pair_bound i d

/-- The number of charged joins does not exceed the 255 positions of a tree. -/
theorem charges_le (i : Fin 3) : (ht i).scarcity ≤ 255 := by
  rw [(counts i).1]
  fin_cases i <;> decide

#print axioms valid_ht
#print axioms counts
#print axioms levels_certified
#print axioms charge_bound
end Uniform2752.Trees
