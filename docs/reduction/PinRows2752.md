# Descending tile rows with fixed tests

Transcribe ReaderPinWeights2752 at 9dc278e90 into Alias29PinWeightData
at 07cc29e1e. In Short2755.Primary.RootGame.Alias29.Reentry.Cover
use the following fold with a fixed outer argument z for the mass.

```lean
private def proposeRows (h : Nat) : Nat :=
  ((List.range (2^h)).reverse).foldl (fun z r =>
    (List.range h).foldl (fun a i =>
      let u := endpoint h r i
      let w := if u = (↑(2^h : Nat) : Int) then denom
               else (mass h z r u h + 3) / 4
      a + (w <<< (24*(h*r+i)))) z) 0

def weights8 : ℕ := eval% (proposeRows 8)
theorem check8 : check 8 weights8
```

Use the same declarations at heights 1 through 7. For d = 2^(h−i−1)
and x = floor((r+d)/(2d)), division gives r < (2x+1)d. Since
r < 2^h, clipping yields r < u ≤ 2^h. Thus each nonterminal
mass reads only higher, completed rows. Initially all digits are
zero. After i iterations at row r the accumulator holds z plus
the first i weights in that row, and the remaining positions through
r are zero. Adding the next weight preserves the statement because
all proposed weights fit 24 bits. Finishing h iterations establishes
the outer invariant at the next lower row. The terminal weight is
denom. Otherwise rounding up gives mass ≤ 4w.

I replayed the signed tile formulas with natural r and the strict
left test l < L, extracting digits by shift and remainder. For all
eight heights the maximum digit was at most 1048576 and every packed
integer matched the original. The initial masses were 262144, 458752,
610304, 734544, 840862, 934989, 1020682 and 1100583. Each is below
4 times 280000. Retain each initial and internal kernel check and
recheck Alias29PinCounts. This implements census 10.10.48. Charge
against the projected 15,671 bytes only once.
