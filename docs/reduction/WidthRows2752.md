# Subdivide the width 26 column checks

Use Alias29.PairLite.Tape.P1.MaskColumns at e2ef9d410. The first
failing slice already uses a single x. Split inside it by flattening
(x,y) to 9*x+y, retaining all nine z and all 18 digits per column.

```lean
def fitsRows (mask : Nat) (B : Rates) (lo hi : Nat) : Bool :=
  (List.range (hi-lo)).all fun j =>
    (List.range 9).all fun z =>
      fits (localDigit mask B ((lo+j)/9) ((lo+j)%9) z) 18

variable {mask : Nat} {B : Rates} {lo mid hi n : Nat}

theorem rows_join (a : fitsRows mask B lo mid = true)
    (b : fitsRows mask B mid hi = true) : fitsRows mask B lo hi = true

theorem slice_of_rows (a : fitsRows mask B (9*lo) (9*(lo+n)) = true) :
    fitsSlice mask B lo n = true
```

For rows_join take j below hi-lo. If lo+j is below mid, apply a at j.
Otherwise apply b at lo+j-mid. The latter index is below hi-mid and
adding mid back recovers lo+j. This works even if mid lies outside
the target interval, because one check then covers the whole interval.
For slice_of_rows take j below n and y below 9. The offset 9*j+y
is below 9*(lo+n)-9*lo. Adding the origin 9*lo and dividing by 9
gives lo+j with remainder y. Apply a there, retaining the z test.

For blocks 7 down to 2, isolate the original definitions and wide
test. Evaluate contiguous row intervals in separate modules, compose
adjacent proofs by rows_join and use slice_of_rows for the original
fits statements. Retain the original part and digits proofs verbatim.
The cut positions only affect check size. The kernel verifies every
interval and both endpoints of each composite. Earlier blocks 8–10
are dependencies of the failing module and have passed on this run.
