# Only construct selected checkpoint cells

In SheetInduction2752 the checker compares each selected local rate
and every in-domain wide rate. Restrict the candidate generator to
the same local support. This changes the producer only.

Write P for chooseMask at the current b, and put Z=1 at b=2 and
Z=9 otherwise. At a fixed k,x,y, the admission condition is

```lean
def needed (P : PickRow) (Z k x y : Nat) :=
  (List.range Z).any fun z => P k x y z

theorem needed_of_pick (P : PickRow) (Z k x y z : Nat)
    (hz : z < Z) (hp : P k x y z = true) :
    needed P Z k x y = true
```

Take z as the witness in List.any_eq_true using List.mem_range.
If needed is false, write a zero block before computing any debit.
Otherwise compute the shared debits and tabulate z, keeping only
selected digits. Use the old wide calculation unchanged. For
q=7..28 the selected positions all have k+size x+size y+size z≤q.
All b=2 positions have z=0. These finite properties have been
checked against the 198 masks. Thus every local cell needed by the
checker has its own digit. Without the second check an invalid z=1
at b=2 would alias the next x digit.

The optional next optimization of the coefficient table uses
r=k+size x, not k alone. Admit r,y,z when there exists x<9 with
size x≤r and P (r−size x) x y z. Each selected position supplies
the witness x and (k+size x)−size x=k. Since k<6 and size x≤4,
the index satisfies r<10. Use an empty coefficient vector on other
indices. Omitting an unselected position cannot disturb any selected
position via carries if the packed digits fit. This last condition
is not needed for soundness. The comparisons and closing caps apply
to the actual decoded values, as in ReplayCheckpoints2752.

## Operation counts

For every (q,b) loop over k<6, x,y<9 and z<Z. Count three local
sums per tuple. For each distinct triple k,x,y add
3 min(D,1+max(0,q−k−size x)) debits. The coefficient count is
10·9·Z before pruning and the number of distinct triples r,y,z
afterwards. The sums across 198 stages are

| Operation | Dense | Selected |
|---|---:|---:|
| Local sums | 2,341,548 | 607,479 |
| Distinct debit groups | 96,228 | 41,749 |
| Debit calls | 2,166,588 | 997,830 |
| Coefficient vectors | 144,540 | 49,221 |

These are counts in the candidate producer. No claim of a corresponding
reduction in kernel comparisons or elapsed time. Use the same Valid
theorems, byRanges, covered and ofRunData for each q. The exact closing
statements in PairedLow are replay9 : ReplayBound 9 through
replay28 : ReplayBound 28, inclusive. Use D=8 through 25 and 9
thereafter. Case split on the three widths and reduce each opening
against the original raised price. The proof is conditional on the
closed comparisons passing.
