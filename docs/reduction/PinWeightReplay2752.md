# Pin weight literal replay

The committed tables in Alias29PinWeightData on main are the reference
for checking the natural shift in the integration branch. The replay
reads them from `40cd89386e59aa70d23e19c62ac559085feb5e32`.
Run `python3 tools/replay_notes.py pin_weight_replay_2752`.

The script pin_weight_replay_2752.py independently fills each packed
table from the last row down to the first. It uses the definitions of
tile, L, R, legal and mass from Alias29CoverTiles, Alias29CoverBits
and Alias29PinWeight. Each endpoint is strictly later than its source
row. Thus the proposal reads only rows that have already been filled.
At the upper endpoint it uses denom. Elsewhere it rounds the mass
divided by four up to a natural number. The checked field width is
24 bits and the offset is 24 times the row-major index.

The replay checks the initial mass bound and the entire packed value.
Measured against the reference revision, all eight literals match
across 3586 fields. The Lean checks remain responsible for proving
the inequalities. The integration repair on `g6elm/pin-weight`
at `2ab5a43a74b26337ffe74609fd7d83db32b9f1b4` uses explicit Nat
binders and Nat.shiftLeft. The replay does not run that Lean code.
