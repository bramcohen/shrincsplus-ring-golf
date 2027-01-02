# Separate the Warm forward invoice from the installed deck proof

There are two uses of the existing ShiftDeck file. The retained consumer
checks Due for the actual deck. The forward invoice only evaluates the
deck and bounds its dutyPrice. We can separate those imports without
changing any value or either proof statement.

## Forward payment uses a nonnegative deck

Fix a LossDeck E and let

```
measuredFor E t =
  (sum j, Load.commonPrice j t * forwardRate (2^500) E j t) * 10^6
```

Assume every value of E is nonnegative. The existing singleRateBound
then bounds dutyPrice E by the cost of singleRate (2^500) E. The
existing forwardEq identifies that rate with forwardRate (2^500) E by
collectEq and beginAdds. Expand tableCost, distribute the factor 10^6
and interchange the two finite sums. This proves
dutyPrice E ≤ sum t, measuredFor E t. No soundness of the comparison
between the real terminal and E is used to establish this upper cost.

Define the existing measured as measuredFor at naturalDeck gridUnit.
The old nonnegativity proof is division of a cast natural by another
cast natural. Its use of div_nonneg remains valid even at unused
coordinates with a zero denominator. The priced lower bound and the
price proof still have to refer to the same proposed deck when we
connect the terminal provider.

## Declaration placement

Move the natural deck values and their local evaluator definitions to
ShiftDeckValue. Keep continuationEq and naturalChecked in ShiftDeck,
importing the separated values. Move forwardRate, forwardEq, and the
price bound into ShiftForwardPrice; ShiftJoined keeps warmTotal and
checkedDelta. ShiftWild needs the forward price declarations. The
consumers of checkedDelta or warmTotal keep explicit ShiftJoined.

In the existing light join, joined and joinedBound are width-price
calculations. Move them together to ShiftLightJoinedRows. The old
joinedTotal and joinedPaid retain the original module and both
suppliers. The four live users of joinedBound and joined need only the
new row file. This isolates the structural terminal proof from the
numeric return through the light join.

The natural deck itself has not yet disappeared. Its values still use
the original numeric evaluator, and the current retained consumer
continues using naturalChecked. This is a staged cut at the exact
same payment boundary. Measure the two incoming edges together before
crediting any provider removal.
