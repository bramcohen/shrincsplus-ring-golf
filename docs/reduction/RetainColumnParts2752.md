# Splitting large degree checks by the first window count

At load six and width 16, degree two of step four has 1010 destinations.
Checking all in one kernel call reached 6.07 GB. Split the columns of
each degree by min(x,3), with x the first window count carried by the
column. Step four gives the following output counts.

| Degree | 0 | 1 | 2 | ≥3 |
|---:|---:|---:|---:|---:|
| 2 | 156 | 302 | 312 | 240 |
| 3 | 278 | 480 | 480 | 96 |
| 4 | 256 | 480 | 128 | 0 |

For every input column, exactly one of the four filters accepts it
when its degree matches. Thus the sum of the four input values is the
unsplit value, by induction on the input list. Apply this identity to
the per-column price. The degree evaluator preserves that value for
each output filter via the slice identity. In the generated lists x
becomes the second window count in the destination state. Verify each
list separately, then radix-sort the concatenation and check the
result against the destination list in the original order. The
radix value identity gives the same sum for every continuation.
