# Next five modules after LargestWritten2752

The 1,803,537 B excess in SheetCosts2752 is a projection with family
substitutions. It has no single linked import graph. On the same
13,954-source inventory as LargestWritten2752 the next five are

| Module suffix | Written B | Initial charge B | Later replacement |
|---|---:|---:|---|
| InteriorBandSieveShortData | 974884 | 156132 | FrontStatus, FullRoute §1 |
| InteriorBandSieveColGroups | 675030 | 334911 | FrontStatus |
| FinalPProductEBankDefs | 662769 | 331546 | ProductStatus, EBank |
| RetainedRankPacking | 634807 | 274751 | RetainedSupply, 5f62127c7 |
| InteriorBandSieveColData12 | 565261 | 242372 | FrontStatus |
| Total | 3512751 | 1339712 | |

No additional saving can be booked by deleting those original files.
For a second view remove the named families in scripts/NextFive2752.py.
The five largest remaining literals are InteriorBandSieveBinsData
4, 5, 3, 6, 2. Their combined 1,484,387 B carry only 80,392 B even
before subsequent changes because SizeRoutes already prices positions
and shared masks. A new supplier must beat that allowance including
its share of support. Ranking this filtered set by initial charge gives
TransportCheckG, RetainedConcrete, FinalPProductPairsV2 and the two
IncompleteD1Rank price and data modules for index 2. These are leads
only. RetainedConcrete and both rank modules have later replacements.

## Transport witness reconstruction

Use the matrix literals of Uniform2752InteriorBandTransportCheckG at
027fe2d842. Encode JG as 130 rows of 40 unsigned little-endian two-byte
cells. Encode WG0 through WG23 as 64 rows of 32 bytes each and WG24 as
one row of 32 bytes. The last row is required at offset 2048. Use an
independent ImageStreamCodec2752 stream per matrix. All 26 round trips
recover each row in order and save 235,449 B before syntax and imports.
Charge the codec once across all clients. Do not subtract the raw saving
from the forecast, whose initial module charge is only 182,909 B.

Use the following interface within the original namespace.

```lean
private def reshape (w : Nat) : Nat → List Nat → List (List Nat)
private def matrix (h w k : Nat) (s : String) : List (List Nat)
def JG : List (List Nat)
def FG : Fast
def WG0 : List (List Nat)
theorem cG0 : chunkOk FG.joint true 512 WG0 = true
theorem cG24 : chunkOk FG.joint true 2048 WG24 = true
theorem certG : Certified FG true
```

For every i from 0 to 24 use the same WG and cG declarations with
offset 512 + 64i. Keep both valG statements verbatim. Decode with
h times w copies of length k and evaluate the reshape at elaboration.
For a rectangle of h rows, reshape of its concatenation returns the
rectangle. Induct on h. Zero returns the empty list. For a successor
the first row has length w, so taking w cells returns that row and
dropping w leaves exactly the concatenation of the remaining rows.
Apply the induction hypothesis. Cell j in row i begins at byte
k(iw+j), and folding its k bytes from high to low recovers the
original by division with remainder by 256. This identifies every
entry after stream expansion. For the actual proof preserve all
kernel checks and the original assembly of certG. No theorem depends
on trusting the external encoder or on an axiom identifying decoded data.

Run scripts/NextFive2752.py with the frozen DIR, REPORT and path to
IssuedRoots2752.py from the inventory suite. It checks dimensions,
integer widths, stream expansion, row reconstruction and the raw delta.
