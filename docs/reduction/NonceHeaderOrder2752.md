# Header costs in the launch schedules

Use this correction with NonceHeaders2752 at 348288344. HC
must respect the O groups as well as namespace boundaries.
For window780 use **9386 B** for HC instead of 13013 when
combining it with O and common namespaces. HP remains 35000 B
for the unprofiled piece or row plan. Under GateVerdict at
7850b5d27 use the reduced ND of 41714. Do not add any new
namespace credit yet.

## Method

Run scripts/NonceHeaderOrder2752.py with python3 -I -B on the S
projection directory followed by launch.tsv and stress.tsv from
LaunchBundles2752 at 3dd96b4d7. The script reuses the lexical
classifier in NonceHeaders2752, the ReaderOpen recurrence at
4882cd10b and GateVerdict exclusions. It checks the three frozen
orders by digest. Only S is priced here.

Maximize the shared open and option saving O within each bundle
at limit five as before, reserving 32 B per repeated member.
Regard each resulting run as one unit. To fuse noncomputable
regions, admit a unit only when every member passes the HC
test and has the same outer namespace. Cut on namespace changes,
missing sources and rejected units. This prevents a noncomputable
region from starting or ending inside a shared command prefix.
Recheck the true opening and closing stack in the package.

| Schedule | O net before reserve | Eligible files | HC runs | HC gross | O + HC after reserves |
|---|---:|---:|---:|---:|---:|
| window780 | 160111 | 1231 | 509 | 18772 | 71932 |
| LB670 S | 144469 | 1233 | 481 | 19552 | 56680 |
| LB790 S | 142478 | 1237 | 490 | 19422 | 54624 |

Deduct 97565 B once for O and half the gross HC. The first
O digest matches GateVerdict. The new LB670 saving compared with
its O-only analogue is 9776 B. These choices are mutually exclusive,
0 μG, medium to high risk, no launch reduction from O or HC alone.

## Namespace construction for S7

Take only an outer namespace at the first non-comment command
after the initial module lines, with a matching named end at the
last command. Reject missing text and the old seven-cell and
FullLowDefs cases. Keep the original order. At a given depth,
take maximal consecutive runs with the same next component.
Open the longest common remaining path for each run. Recurse
on the stripped paths, making a file whose path is exhausted
a local body there and a barrier for further recursion. Close
the common path after that run. Keep each body in its own scope.
Induction on the remaining path length shows that the concatenated
open components at each body are exactly the original path.
For a segment of length L bytes charge 16 + 2L for the opening
and closing commands including newlines. This charges all splits.
Preserving path components alone does not establish visibility.
Check relative namespace lookup, local attributes, instances,
private identifiers, options, syntax, command boundaries and
all retained declarations before accepting a run.

| Schedule | Original pairs B | Shared pairs B | Gross saving | With five family barriers | Broad barriers |
|---|---:|---:|---:|---:|---:|
| window780 | 821306 | 163194 | 658112 | 495454 | 451504 |
| LB670 S | 811966 | 147092 | 664874 | 505002 | 454886 |
| LB790 S | 811966 | 155740 | 656226 | 497818 | 448432 |

The five exclusions are FinalPProduct, ProductScalar, RimArithmetic,
ShrinkTrim and Load. The broader screen additionally excludes
ChainRim, Alias29Check, Alias29Eval, Alias29Cached, Interior, Image,
Salt and Sign. Matching uses substrings. These screens show how
sensitive the existing **500000 B** S7 target is to changing the
families. It is plausible on the original paths but cannot be
guaranteed after large replacements. At the broad screen window780
needs another 48496 B of retained sharing to meet S7. Rebuild the
namespace tree after applying the chosen family rewrites. Charge
any renamed components on surviving commands only.

## Buying time

As a conservative substitution, remove the whole 538254 B
window saving and allow only 443650 B for the LB670 S remainder.
That costs 94604 B before rewiring the fixed modules. With fixed
S7 and relative to the GateVerdict O-only number, add
62546 − 56680 = 5866 B. Against this 100470 B reserve,
ND and HP together free 41714 + 35000 = 76714 B, leaving
**23756 B** to fund elsewhere if starting before ND and HP.
If ND is already counted in the balance, the remaining charge
is **65470 B** after HP. The 31316 B R credit is outside S.
Do not apply the LB670 charge or credit on top of the alternative
window780 plan. This is a sensitivity on the two inventories,
not a measured difference for a common final package.

LB670 saves 328.32 CPU s relative to 727 launches only when
the LC selection, bundle and dependency assumptions hold.
No 727-launch cost is inferred from the window780 name.
LB790 costs 362.88 CPU s more than 727. Peak and body regressions
are open. Keep the high scheduling risk and require the queue test.
