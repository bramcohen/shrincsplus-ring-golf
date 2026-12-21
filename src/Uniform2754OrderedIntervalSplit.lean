import Uniform2754ChainRepairRoundSheets
/-!
UNTESTED (not built by the author).

Piece (53): an archive `Interval` check split into independent pieces, so each piece is its own `decide +kernel` theorem
(lower peak memory, parallel builds; the pattern of PRs 33 to 35).

`Rounded.checked` turns `verify F X lo (hi - lo) = true` into `Interval F X lo hi`, and `Interval.join` glues adjacent
intervals.  So:

* `interval_of_three`: `Interval F X 0 78` from `verify F X 0 26`, `verify F X 26 26` and `verify F X 52 26`;
* `interval_of_six`: `Interval F X 0 78` from six pieces of length 13 (`n = k + h` in `[0, 13)`, `[13, 26)`, ...).

The statements of the consumers (`Rounded.correct_of_archive`, `dateTwelveBound_table8_of_sheets`) are unchanged: they take
`Interval F X 0 (77+1)`, and `77 + 1` is `78`.

No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Rounded

theorem interval_of_three {F X : Sheet} (p1 : verify F X 0 26 = true) (p2 : verify F X 26 26 = true)
    (p3 : verify F X 52 26 = true) : Interval F X 0 (77+1) :=
  ((checked (lo := 0) (hi := 26) p1).join (checked (lo := 26) (hi := 52) p2)).join
    (checked (lo := 52) (hi := 78) p3)

theorem interval_of_six {F X : Sheet} (p1 : verify F X 0 13 = true) (p2 : verify F X 13 13 = true)
    (p3 : verify F X 26 13 = true) (p4 : verify F X 39 13 = true) (p5 : verify F X 52 13 = true)
    (p6 : verify F X 65 13 = true) : Interval F X 0 (77+1) :=
  (((((checked (lo := 0) (hi := 13) p1).join (checked (lo := 13) (hi := 26) p2)).join
    (checked (lo := 26) (hi := 39) p3)).join (checked (lo := 39) (hi := 52) p4)).join
    (checked (lo := 52) (hi := 65) p5)).join (checked (lo := 65) (hi := 78) p6)

#print axioms interval_of_three
#print axioms interval_of_six

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Rounded
