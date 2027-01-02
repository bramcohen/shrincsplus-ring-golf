# Cross-file references under the signer name allocation

W21.70 extends only W22.SN at 9882a9262. Do not also take
the alternative signer renamings, or credit these tokens to
MIN or to a separate namespace or local binder pass.

## Screen

Use the same frozen overlay, bypass list and blob directory
as ReaderDefaultProof2752. The following pipeline runs the
frozen W22.SN screen with the blob source adapted to the overlay
and extends its measurement. It changes no Lean file.

~~~sh
git show 9882a9262:docs/reduction/scripts/NonceSignerNames2752.py |
  python3 -I -B docs/reduction/scripts/ReaderCrossNames2752.py > "$scratch/cross.py"
python3 -I -B "$scratch/cross.py" "$overlay" "$bypass" "$blobs"
~~~

Script digest 827e44ef09a8d9b04eacebecbd515eaa6390d91cac26914967efabf46df37b94.
The original map digest matches W22.SN, with 5003 proposed
names and 93080 B gross. Of these, 4025 lowercase-initial
names at least eight bytes long get three ASCII bytes starting
with y or Y, skipping used tokens. Keep the other allocations.
The same-file counts including reports then save 10483 more
bytes. In other surviving files there are 3868 distinct
(name, client) pairs. Count at most three references per pair
and ten per name. This gives 34452 B more. The mapping and
pair trace digest is
d3f1ef4470d6ce05f03716f4e7e47afc63e02911fda6405e2d5ccbe2fa4a151b.

## Rejection allowance

Charge each local credit once to its defining file. Allocate
external credits up to the ten-hit cap by ascending client
name. Charge each such credit in full to **both** endpoints.
For any 250 modules whose credits are excluded, each lost
credit appears at least once among their charges. In particular
this estimate is valid without assuming the 250 largest local
files are also the largest clients.

With open BigOperators the counting statement is

~~~lean
theorem endpoint_loss {M E : Type} [DecidableEq M]
    (bad : Finset M) (items : Finset E) (ends : E → Finset M)
    (v : E → ℕ) :
    (∑ e ∈ items, if (ends e ∩ bad).card = 0 then 0 else v e) ≤
      ∑ m ∈ bad, ∑ e ∈ items, if m ∈ ends e then v e else 0
~~~

Commute the sums on the right. For each e the inner sum is
the intersection cardinality times v e by filtering. If the
cardinality is zero both contributions vanish. Otherwise it
is at least one, sufficient by monotonicity. Apply the sum
inequality. Sorting charges in decreasing order bounds every
250-element subtotal by the first 250, since at each rank
the selected charge cannot exceed the global charge there.

The gross total is 138015 B. The 250 largest charges sum to
83005 B. The remaining 55010 B cover W22.SN's 40000 B and
a 5010 B further reserve, leaving **10000 B incremental** at
0 μG and 0 CPU s credit.

This is a lexical estimate. Excluding a client from the count
still requires updating all resolved uses of a renamed symbol
in that client. If an occurrence cannot be rewritten safely,
reject the entire rename and count the owner among exclusions
or debit the additional loss. Preserve all axiom checks and
the candidate interface. Require the global label allocation
to avoid imported and generated names, shadowing, notation,
strings and reflected lookups. Check elaborated declarations
under the inverse map and rerun clients and kernel validation.
Only a successful integrated copy can establish actual bytes.
