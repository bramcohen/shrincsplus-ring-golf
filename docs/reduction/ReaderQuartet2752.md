# Four independent PC decisions per declaration

Trade PQ is a source-only refinement of ReaderCombined2752 at
0b121828e. Spend 0 μG, target **265088 B** less source with
0 CPU s credited and high integration risk. Keep the original
slice predicates and their per-slice checks. Verify memory and
heartbeat consumption before using this estimate.

## Statement and proof

Work inside a fresh namespace containing the stream predicates.

```lean
def Quad (p : ℕ → Bool) (j : ℕ) : Prop :=
  ∀ i : ℕ, i < 4 → p (4*j+i) = true

theorem four {p : ℕ → Bool} {j : ℕ}
    (a : p (4*j+0) = true) (b : p (4*j+1) = true)
    (c : p (4*j+2) = true) (d : p (4*j+3) = true) :
    Quad p j

def Runs (p : ℕ → Bool) (j : ℕ) : ℕ → Prop
  | 0 => True
  | n + 1 => Quad p j ∧ Runs p (j+1) n

theorem runsAt {p : ℕ → Bool} {j n : ℕ}
    (ok : Runs p j n) (i : ℕ) (lo : 4*j ≤ i) (hi : i < 4*(j+n)) :
    p i = true

def clip (f : ℕ → Bool) (n i : ℕ) : Bool :=
  if i < n then f i else true

theorem finishRuns {f : ℕ → Bool} {n : ℕ}
    (ok : Runs (clip f n) 0 ((n+3)/4)) :
    ∀ i < n, f i = true
```

Prove four by the four cases of i below 4. For runsAt induct
on n generalizing j. At zero the bounds contradict one another.
In the successor case split on i < 4(j+1). Below the boundary
use ok.1 at i−4j, which is below four by the two bounds. Restore
the index using 4j+(i−4j) = i. Otherwise apply induction at
j+1 to ok.2 using j+(n+1) = (j+1)+n. For finishRuns the inequality
n ≤ 4((n+3) div 4) follows by quotient and remainder. Apply
runsAt and reduce clip at the given i < n. This does not allow
a shortened stream. The count n must still equal the length
required by the independently verified PC coverage lemma.

## Generated shape

For example if p000 is a closed alias for clip f n and n is
between five and eight, inclusive, use the following layout.

```lean
private theorem t0000 : Quad p000 0 := by apply four <;> decide +kernel
#print axioms t0000
private theorem t0001 : Quad p000 1 := by apply four <;> decide +kernel
#print axioms t0001
private theorem g000 : Runs p000 0 2 := ⟨t0000,t0001,True.intro⟩
#print axioms g000
```

Use finishRuns on g000 for the clipped stream. The four actual
goals are closed since apply four first unifies the conclusion
with fixed p and j. Neither the stream predicate nor the index
can depend on free local parameters. Every assembled theorem
including the shared helpers retains its own axiom report.
Do not put a 4-way theorem across file or stage boundaries.
This is paper syntax, awaiting queue validation.

## Accounting

Run `python3 -I -B docs/reduction/scripts/ReaderQuartet2752.py`.
Keep the 788 independently clipped streams of PC. For each
stream of length m with limit L, use ceil(m/(4L)) declarations
because ceil(ceil(m/L)/4) is the same integer. There are 2253
declarations, at most 14 per stream. Hence four-digit theorem
numbers and three-digit stream numbers suffice. The example
budget line with a three-digit group index uses 94 B including
the axiom print and another six B for its tuple entry. Allow
112 B each. Preserve all 2415 reserve checks at 80 B individually.
Allow 128 additional B per stream for its assembly and 8192 B
for shared lemmas. The individual predicate declarations and
coverage proofs remain in the PC interface allowance.

    old = 7831 · 80 = 626480
    new = 2253 · 112 + 788 · 128 + 8192 = 361392
    difference = 265088
    revised step target = 1553680 − 265088 = 1288592

If four exceeds memory, two per theorem gives 4128 declarations
before reserves and saves 55088 B with the same other allowances.
Do not stack the alternatives. This does not justify multiplying
the slice limit by four in a single Boolean evaluation. The proof
combines independent decisions. The elaborator or verifier can
still retain all four at once. Include any added auto-generated
declarations in export and replay measurements.
