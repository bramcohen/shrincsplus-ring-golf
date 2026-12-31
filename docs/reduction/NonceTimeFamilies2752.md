# Which residual families can disappear together

| ID | Stage | Owner | Risk | Evidence | Δ μG | Δ B | Δ CPU s |
|---|---:|---|---|---|---:|---:|---:|
| W22.T13 | 2 | astra-w22 | high | WalkSigner COPF removal component | 0 incremental | included COPF | −719.58 gross |
| W22.T14 | 2 | astra-w22 | high | joint dominator test | 0 | 0 | 0 |

T13 is the gross observed body change against TR2/3 in the S
inventory alone at launch price 5.76. It replaces overlapping
CW3, OW, PX and WF credits. It excludes replacement work and
all newly reached supplier bodies. The 189 removed modules total
881124 raw projected bytes, with 94 measured and 95 untimed.
Pricing the missing 95 at 4.46 adds 423.70 CPU seconds of gross
credit. Do not book this as a net saving or apply it to TR7.

Run `python3 -I -B docs/reduction/scripts/NonceTimeFamilies2752.py PROJECTION rest8847.tsv manifest.tsv`
with NonceTimePlan and NonceTimeRank inputs. The reader adapts
WalkSigner2752 at 2d58e6319. Use the two security roots plus
SourceFinalCheck2752 and a synthetic root importing all 213
signer boundary names. Keep all old LC edges for reach but omit
the 124 names from timing. This can overstate retained work after
LC. Per WalkSigner, ten absent supplier sources have unknown
edges. Additional reader roots could also restore dependencies.

For a module m let D(m) be the intersection of D(c) over all
its direct clients c, adjoining m itself. Use only {m} if there
are no clients. By induction from roots, x belongs to D(m) iff
every path from a root to m visits x. Therefore deleting x and
all incident edges leaves exactly the modules it dominates
unreachable. A replacement with new requirements can recover
some or all of these modules. The graph calculation does not
grant permission to discard any theorem.

## Measured bodies first

Of 7296 residual S names, 998 observations contribute 5039.81
CPU seconds after clipping. The other 6298 are unpriced here.
For each potential deletion count only dominated residual S
names. In decreasing order of measured body cost skip a candidate
if its residual set intersects one already printed. The first
ten disjoint groups follow. The launch component is separate.

| Dominator (prefixes shortened) | CPU s | S files | Untimed | Raw B |
|---|---:|---:|---:|---:|
| SourceRankPrice2752 | 508.50 | 86 | 42 | 193132 |
| TransportBottomDriverOuterMeterReduced | 474.64 | 112 | 0 | 371356 |
| LocalFourM1 | 368.67 | 154 | 78 | 755868 |
| Signer boundary root | 308.77 | 158 | 65 | 737994 |
| ChainRadiusProofTenInvoice | 255.45 | 55 | 1 | 212985 |
| SmallCertified | 221.41 | 50 | 42 | 133781 |
| ChainRadiusProofForward | 205.31 | 52 | 3 | 215287 |
| FinalPProductRankSlicesAll | 154.48 | 201 | 179 | 1148929 |
| TransportBottomDriverOuterPhysicalAccount | 99.88 | 21 | 0 | 61548 |
| TransportBottomDriverOuterFib | 79.35 | 30 | 11 | 62875 |

## Removal decisions

* Keep the 86 reentered names unless replacing the Walk receipt.
  They cost 508.50 body seconds. They are precisely the additional
  S reach of the third root. Even with Q3 itself absent, the
  remaining panels cannot be charged to the deletion.
* Keep MeterProgram. At cae8a714ff OuterPhysicalBook uses
  recordOf in its trial, so bypassing FinalDispatch21 alone cannot
  remove the 112. A narrower edit is to bypass MeterReduced
  to MeterProgram in PhysicalSample after removing FinalDispatch21.
  FinalRows21 uses OrbitPrices.reduced, a different declaration.
  Reserve zero until checking all consumers. Keep PhysicalAccount
  and Fib pending equivalent physical inputs.
* Keep LocalFourM1. RetainAssembly line 61 still applies
  retain_natural. Keep the signer boundary until supplying the
  signer otherwise. Its group includes verifier dependencies.
* Keep TenInvoice. Even though JointPrune uses just early lemmas
  such as muteMin and pickedCount, TenBudget at 339386afd builds
  chargedDeck from tenMenus and applies tenDue. Keep Forward too.
  Integer line 50 applies integerBound.
* Keep SmallCertified on the present route. ChainDetailedReceipt
  applies Series.fallback in both memo and receipt. The latter
  explicitly falls back on uncovered states, so covering only
  supported detailed rows does not discharge it. A replacement
  for low_exact need only prove the same ≤ direction in fallback
  and fallbackRadius. It must also cover the scalar consumers.
* The two security roots import RankSlicesAll. Before including
  the signer boundary this dominator appears to own 931.67
  body seconds over 585 S names. Only 154.48 over 201 survive
  this test. No rank deletion unless replacing the rank proof.

No second complete LC-sized removal is established by these
single-vertex tests. The next search should target mixed files
with old theorem tails and families behind multiple clients.
