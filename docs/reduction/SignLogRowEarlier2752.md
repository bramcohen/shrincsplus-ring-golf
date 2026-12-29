# Earlier stage locations on an installed log row

## Approach

Use the replay locations for all prefix environments. Restrict
an arbitrary hash to the finite domain and choose a zero tape.
The permitted locations exclude message inputs.

## Estimate

The calls are identical on the permitted locations. No exceptional
event or numerical slack is needed.

## Proof

The table on the restricted hash agrees with it at every permitted
location. Transfer the within-set statement along this agreement,
then induct on the oracle computation to cover the actual calls.
A common location misses the chosen row by disjointness. A higher
row misses it by uniqueness of the row index. These alternatives
exhaust each earlier stage's permitted locations.
