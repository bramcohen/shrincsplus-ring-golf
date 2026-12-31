# Recover the sparse fee aggregates from the minimal supplier

FrontStatus removes RetainedFrontAgg (133335 B), RetainedFrontMenus
(168817), MenusAll (16014) and MenusCheck (12349), totaling 330515.
This does not touch InteriorBandSieveAggData0 through AggData6. Those
seven files carry 30963, 5298, 13107, 24032, 29352, 32409 and 32671 B
in the frozen inventory, totaling 167832 B. Their reference source
size at 027fe2d842 is 258356 B. Keep AggLookup and AggFast.

## Carry bound

Fix last age z < 7, least age e < 3 and missing endpoint count h < 3.
Use the three namespaces open in AggData0. Define the candidate supplier
in Uniform2752InteriorBandSieveMinimalLookup as follows.

```lean
def aggregateRows (z e h : Nat) : List (Nat × Nat) :=
  Uniform2752InteriorBandSieveMinimal.sparseRoot 4386
    (((List.range 7).map fun a =>
      if eta a z = h then fee a z * encB 72 12 (minTab z a e) else 0).sum)
```

By encB_eq the packed input is the sum of the listed counts times
the corresponding powers of B = 2^72. The indices are distinct by WF.
For each position and each of the seven first ages a, the contribution
is zero or at most (2^34 − 1) times 127 times 63, because a+1 ≤ 7 and
z ≤ 6. The coefficient after summation is less than 2^50 since
7 × 127 × 63 = 56007 < 65536. Thus the integer sum has no carries
between fields. With positions below 4386 it is less than B^4386 by
the geometric series bound, so the extraction induction of MinimalReplay
returns precisely the nonzero coefficients in descending position order.

The 34-bit bound and the smaller position bound do not follow from the
100000 and 72-bit WF test alone. The replay checks both on the concrete
inputs. Keep every original tab_ok kernel check to discharge the actual
requirements, including the full packed equality even if an input were
out of range. For z = 0 the exact interface in its original namespace is

```lean
def tab : Nat → Nat → List (Nat × Nat)
theorem tab_ok : ∀ e < 3, ∀ eta' < 3, Desc 4386 (tab e eta') = true ∧
    (tab e eta').all (fun x => decide (x.2 < 2 ^ 50)) = true ∧
    (∀ a1 < 7, (minTab 0 a1 e).all (fun x => decide (x.2 < 2 ^ 34)) = true) ∧
    encB 72 12 (tab e eta') = ((List.range 7).map fun a1 =>
      if eta a1 0 = eta' then fee a1 0 * encB 72 12 (minTab 0 a1 e) else 0).sum
```

Substitute z for the last age in the other six. Materialize each of
the nine input lists separately by eval%. Preserve the default [] at
out-of-range arguments and the 63 public d names.

Run python3 -I -B docs/reduction/scripts/AggregateReplay2752.py. Starting
at the arc recurrence it reproduces all 13680 ordered pairs. The largest
coefficient is 163176240343347. This test is independent of the downstream
bin replay, which starts from the historical aggregate tables.
