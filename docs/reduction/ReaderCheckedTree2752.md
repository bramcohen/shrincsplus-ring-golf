# Balanced proof trees in the numbered Alias29Check modules

Trade ACT replaces SS17. Spend 0 μG, save 497000 B in this
family, or 20000 B incremental against its prior 477000 B
estimate. Credit 0 s. High integration risk because multiple
independent decisions now occur in the same theorem. This
keeps the original Tree.test inputs and the complete checked
plan. Do not merge the separate Recover.Load namespace into
these declarations.

## Regeneration rule

Use Alias29AdjustedTree at 339386afd. Keep the following existing
interface inside Alias29.Integer with its actual proof.

```lean
theorem Tree.join (f : Nat → Nat) (t : Tree)
    (hl : t.left.test f = true) (hr : t.right.test f = true) :
    t.test f = true
```

A proof certificate at depth zero is a proof of the test itself.
A certificate at depth d+1 consists of depth d certificates on
both projections. Induction gives the root proof by Tree.join.
This does not require a perfect input tree. At a leaf both
projections are the same leaf and the left premise suffices.

For each complete proof tree with uniform leaf depth d, leave
the original root signature and replace all its local child
theorems by d levels of Tree.join applications followed by
a separate decision at each leaf. For example at depth five
in Alias29Check10B the paper template is

```lean
theorem q1 : Tree.test a1 t1 = true := by
  iterate 5 all_goals apply Tree.join
  all_goals decide +kernel
#print axioms q1
```

If the front end does not accept this iteration syntax,
emit five consecutive lines of `all_goals apply Tree.join`.
For a resource failure split at an internal node, keep both
child declarations with their axiom reports and apply the
same construction recursively. Reprice the result. Preserve
all root names and keep all retained theorem audits. Check
references to removed internal names on the target branch.
The same short labels in Uniform2754Load are different declarations.

For the size statements introduce this common abbreviation
within Alias29.Integer after the definitions are available.

```lean
abbrev Sz (q j u i : Nat) :=
  shapeSafe q j (phase u q i) ∧ singleSafe q (uniform u q i)
```

Keep q,j,u,i as written in each original statement. In
particular the late width cases must use their actual phase
indices. Unfold Sz before a rewrite that expects phase or
uniform explicitly. The sizeAll conjunction then has exactly
the former type by definitional equality.

## Census

Run `python3 -I -B docs/reduction/scripts/ReaderCheckedTree2752.py sizes.tsv --rows`.
The list of module, lines, root, depth and saved bytes has
SHA256 with LF
`dbc42d2f3849f19f838f5ba01d857d0690d01883ff4e64260fb48ce7fddf2b2a`.
The script checks that every selected label path is distinct,
uses exactly the indicated projections, and is either a kernel
decision at the common depth or a join of both named children.
The 2^(d+1)−1 count and path bound imply completeness.

There are 3,32,16,135,20 trees at depths one through five,
respectively. The 206 roots retain 3062 leaf decisions. They
replace 527601 B by 25544 B, saving 502057 B before adjustments.
The 528 exact size substitutions add 28428 B. Hold 33485 B
against the common abbreviation, unfold lines, axiom reports,
alternative tactic syntax and splits. This counting excludes
all non-numbered Alias29Check modules and any untargeted
parts of the numbered files. Require a queue pilot at depths
four and five before taking the saving. No test of the actual
Lean grouping has been performed here.
