# Direct large-index identity in the Walk client

At 275c88ebb in Radius.Reuse.Later.Walk2752 import
Uniform2754LightJoinedSplit in place of Uniform2754LightLargeTickets.
Use the local specialization of WalkFlight2752 at 34ec74167.

```lean
private theorem joinedMeasured (t : Fin 28) (lo : 19 ≤ t.val) :
    joined t = measured t
theorem source_joined (rows : WidthRows) (t : Fin 28) (ht : 6 ≤ t.val+1) :
    joined t ≤ refinedCap t
```

The match defining joined has explicit branches precisely for
indices 2 through 18. Destructure t as v with v < 28. Under lo the
nine values 19 through 27 all take the default branch definitionally.
These are loads 20 through 28. At smaller indices ht supplies 2 ≤ v,
so joined_eq_sum applies with settingsAt. Do not extend that equality
to the high indices. For those use joinedMeasured, then entire and
flightUpper at sourceCuts t with check_grid and ready_grid from
Uniform2752WalkGuardGrid. Thus both branches give the same subtotal
upper bound. Apply the original width and glue inequalities unchanged.
Keep the entire ticket route available to independent clients.

Run `python3 -I -B docs/reduction/scripts/WalkMeasured2752.py DIR ROLES`
with the PolynomialInputs2752 inputs. Its 40 lines have SHA256
`1550f03e524720f9870da6d536bf530ea3a3670fd1d56e6ba76ce7457f88e18f`.
Only this client enters LightLargeTickets on the planned graph.
The edge to LightJoinedSplit shortens an existing path. Thus it cannot
introduce a cycle or any new reachable module. Recomputing reach
from every retained root removes 37 modules. This already excludes
the ticket intermediates removed in ResidualImports2752.

Count 62,717 in other few-time proofs and 64,346 in Reduction before
replacing the 2,864 client allocation by actual new source. Do not add
the old LT estimate, WH, WD or other Walk header credit. This assumes
no new root consumes ticket facts. Recheck SourceWalkGrid2752 and
SourceFinalCheck2752. Earlier work on the direct Walk checks may still
need to land independently.
