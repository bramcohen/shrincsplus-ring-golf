# Entry slots and the near bit

Fix the log positions and the history. Enable exactly the ordinary
entry slots and, when present, the one near marker slot. Require the
ordinary slot date to be the block origin plus prior(draw.start) for
its rank. The optional marker has a fixed date below 44, and a fixed
direction on the name fibre. For each forced lane its block and its
local coordinate must agree with that date and its name with that
marker. In the immediate case there is no forced lane. These conditions
are on slots, before choosing the release dates.

For an off-to-on transition at 4z+j take the participant at j+1, which
is still in the closed block even for j=3. The meeting interval includes
j+1 and excludes j. Hence its start is exactly j+1. Pool membership
excludes an initial lane, identifies prior(start) with j on an ordinary
lane, and identifies j with the prescribed coordinate on a forced lane.
Decoding or the marker condition now gives an enabled slot at that date
with that name.

Release an enabled slot at endAt(C,date+1) for its assigned name,
and any other slot at its date. This supplies Entries of the release
argument. For the opposite inclusion every enabled slot has its first
bit in localBits by insertion for ordinary ranks, or fixed on the fibre
for the near marker. Append the central span beginning one date later.
An inactive slot pays an empty interval. Finally a required near bit
at the marker date belongs to the interval since endAt(C,date+1) is
at least date+1, regardless of whether the marker arrived.
