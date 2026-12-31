# Unit-scale packing for the two Terminal sums

In Paired.Duty.RefinedGate on 15986510b, store the two peak products
at unit scale. Every slot count from 0 to 6 uses the same stride 7
even if its physical lane previously had stride q+1. The factor
d^q stays outside by [TerminalNormalized](TerminalNormalized2752.md).

```lean
def unitCode (r : ℕ) : Factors → ℕ
  | [] => 1
  | f :: fs => (1 + f.1*r + f.2*r^7) * unitCode r fs

def fieldBase : ℕ := 2^18

def firstCode : ℕ → ℕ
  | 0 => 1
  | 1 => 1 + 8*fieldBase + 8*fieldBase^7
  | s+2 => (1 + (if s = 0 then 8 else if s = 1 then 4 else 2)*fieldBase +
      2*fieldBase^7) * firstCode (s+1)

def pairCode (s : ℕ) (h : Bool) :=
  if h && decide (2 ≤ s) then (1 + 4*fieldBase^7) * firstCode (s-1)
  else firstCode s

def pairFactors (s : ℕ) (h : Bool) :=
  peakFactors s (min (if h then 2 else 1) s)

theorem unit_eval (r : ℕ) (fs : Factors) :
    (weighted 6 1 fs).eval r = unitCode r fs

theorem field_read (R z i : ℕ) :
    _root_.Alias29.Radix.unpack R z i = z / R^i % R

theorem pair_data : ∀ s : Fin 7, ∀ h : Bool,
    unitCode 1 (pairFactors s.val h) < fieldBase ∧
    unitCode fieldBase (pairFactors s.val h) = pairCode s.val h

theorem pair_read (s : ℕ) (h : Bool) (hs : s ≤ 6) (e l : ℕ) (he : e ≤ 6) :
    pairCode s h / fieldBase^(e+7*l) % fieldBase =
      triangle (pairFactors s h) e l
```

Induct over the list and evaluate each twoRates at r. Induct over
the field index, generalizing z. In the successor step use
(z/R)/R^i = z/(R*R^i). For pair_data there are fourteen input pairs
including the duplicates at 0 and 1. Compute both expressions on each
pair by kernel reduction. The largest evaluation at one is
17·11·7·5³ = 163625. For the first choice insert (8,8), then (8,2),
then (4,2), then only (2,2). For the second choice treat its extra
(0,4) as the last insertion after the first product at s−1. These are
commutative products. The mass bound permits readEval on weighted 6 1.
Its list length is s by peakFactors_length. Apply weighted_coeff with
the supplied early index bound, then simplify the unit power.

Run `python3 -I -B docs/reduction/scripts/TerminalPacked2752.py`.
Direct recursion without memoization visits 24,019 triangle nodes
for 164 fields. Twelve independent products would use 41 factors.
A shared firstCode sequence uses eleven extensions, including the
initial nontrivial row, then a quotient and remainder per field.
The twelve natural words have 5,246 significant bits in total.
This counts arithmetic and payload only. A Lean consumer must share
the first codes to realize these counts. There is no change in μG.
