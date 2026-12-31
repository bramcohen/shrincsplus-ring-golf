# Carry check for both tags (6.2.2.13)

Let V : Weight → List Nat specify the rounded mask counts for the
current entrance c and exit h. For each weight w assume its lookup
returns (encode K.field (lanes (V w)), weight (lanes (V w))).
This is lanePrice on a present law entry. A missing entry has V w = [].
Use the same active range, admissibility and tag tests as cell.
Start with two empty lists and append times w.2.2 (lanes (V w))
to the indicated list. Write (x,y) for the result.

    cell K C rows c h =
      (encode K.field x, encode K.field y, weight x + weight y)

For arbitrary initial lists this triple intertwines updates by
encodeAdd, weightAdd, encodeTimes and weightTimes. Induction on
each fold transports the identity to the result. A successful
guard implies each weight is below 2^K.field. Apply readMass at
selector (0,0) on every index to get

    fields K (cell K C rows c h).1 = tab (coeffAt x)
    fields K (cell K C rows c h).2.1 = tab (coeffAt y).

By coeffAdd, coeffTimes and laneAt these are the separate sums of
the original weighted counts.
