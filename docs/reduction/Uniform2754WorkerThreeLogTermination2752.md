# Termination obligations for the 15-payment log signer

**Target for a Lean proof.** For every signing input and every
fixed hash table, prove at most **139,844,304 blocks** and
**48,837,822,880 residual cycles** on the bounded image. Together
these give **67,017,582,400 cycles**, with 1,701,894,336 to spare.
This note proves the composition from local bounds. The machine
lemmas for the changed image remain obligations.

The instruction reference is the [80-word proposal](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d96ca94d37d7c05a3872caac4ce6d086580c1d9f/docs/reduction/Uniform2754WorkerThreeLogCap2752.md#2-rv64-specification),
digest `eb9d8170d58ff9752e434eea4de4a8845bdefaa05c47625c701eb69b5b951ce3`.
PCs and addresses are hexadecimal. Sizes, offsets and counts
are decimal.
Check the instruction windows and payload when instantiating the
proof for an installed image. Only §6 needs probability hypotheses.

## 1. Local theorem statements

Reuse `Prices`, `Plan` and `Plan.cycles` from
[SignLoopTermination](../../src/SignLoopTermination.lean).
Set N = 2^25, D = 2^21 and K = 15. Use the following plan, in
the order entry, scan, attempt, finish.

```lean
def plan : SignLoop.Plan where
  blocks   := ⟨650000,     1,   9000000,    0⟩
  ordinary := ⟨4415500000, 470, 2830000000, 1000000⟩
```

Fix a submission `s`, input `x : Input s.sizes .sign`, and
`h : Hash`. Write `Seg P t b o` for
`FixedSegment (s.image .sign) h P t b o` from
[VerificationFixedHash](../../src/VerificationFixedHash.lean).
Here b counts compression blocks and o bounds residual cycles.
Use the same h on both sides of every bind. This allows a leaf
proof to reuse an answer to a repeated query.

Let i count scans already consumed, j failed payments. Define
`Active i j := j < K ∧ i + D*j < N`. The two image predicates
`Ready i j t` and `Pay i j t` are described in §2. Both imply
`Active i j`. Pay uses the **pre-scan** indices. The following
is a statement schema with the ambient parameters suppressed.

```lean
def Cut (i j : Nat) (t : MachineState) : Prop :=
  Ready i j t ∨ (¬ Active i j ∧ t.pc = 0x136c)

def Done (_ : MachineState) : Prop := False

entry  : Seg (Ready 0 0) (initialState s .sign x) 650000 4415500000
scan   : ∀ i j t, Ready i j t →
           Seg (fun u => Cut (i+1) j u ∨ Pay i j u) t 1 470
paid   : ∀ i j u, Pay i j u →
           Seg (Cut (i+1) (j+1)) u 9000000 2830000000
reject : ∀ t, t.pc = 0x136c → Seg Done t 0 3
```

A segment may stop without reaching its postcondition. Use
`FixedSegment.closed` on a terminal [Segment](../../src/VerificationSegment.lean)
branch, including a miss in fetch, a fault or a stopping ECALL.
Close an early top rejection inside entry and a successful issue
through HALT inside paid. A local tree miss still runs the failure
handler and retry. The reject obligation covers the two loads of
immediates and the stopping ECALL. Charge every executed prefix.

## 2. State at the cuts

### Ready at 1238

* Require j ≤ i, x2 = 18d0, x25 = i, x26 = N − D·j and
  `(t.getMem 0x18d8).toNat = j`. Use the 64-bit PAID word,
  including its zero high half. The saved COUNTER at 18d0 can
  lag after skips. For the scan index on a skip, use x25.
* Copy the header and seed fields of [Ready](../../src/SignGateHash.lean),
  with the new limit. Carry the target constants, marks, saved
  tables, input words and history reads used by
  [Live](../../src/SignGatePaid.lean) and
  [ResumeData](../../src/SignRejectRetry.lean). Replace both
  26-slot equalities by `fs.length = j` and `PAID = j`.
  Carry [Both](../../src/SignLogWrite2752.lean) for fs. This
  includes the bitmap and the ordered exact log. Its count word
  at 58200 is the number of logged keys, at most j. The 26-key
  allocation still suffices.
* If carrying the semantic tape, retain
  `st.2 q = h (SaltWire.index entry h q.val)` for q.val < i.
  The next position is i. In the notation of
  [SignLogSaltHistory](../../src/SignLogSaltHistory2752.lean)
  take n+1 = N−i and write at `Refresh.pos (2^25) n`.
  The changing allowance N−i−D·j has no role in the salt address.

At entry, establish zero COUNTER, PAID, row and pair tables and
log count from initialization and preservation through HT3 and
setup. At a skip, x25 increases exactly once. The direct miss goes
through 1364. A coordinate or history miss has already advanced
and goes through 1220. In both cases 1368 compares i+1 against
N−D·j. Parameterize `skip'`, `restore_steps'` and `HistoryExit`
by this limit. Their old statements in [Skip](../../src/SignLogSkip2752.lean),
[Paid](../../src/SignLogPaid2752.lean) and the history file fix 2^25.

### Pay at 13c0 and retry at 1450

To define `Pay i j u`, retain a witness t with `Ready i j t`
and its history fs. Put `a = h (SaltWire.index entry h i)`.
Require a place p with `selectPhys mark fs a = some p`
and `Paying t u i a p`. Use the same entry, mark and history
in all these fields.

At 13c0 the [Paying](../../src/SignHistoryPath.lean) fields give
x25 = i+1 and the row, pair and bit in x18, x19, x20. PAID still
equals j. Save the three fields at 1910, 1918, 1920, write i+1
to 18d0 and j+1 to 18d8. Prove these facts through the decode
and [HT2 entry](../../src/SignLogToHT22752.lean). Keep the packed
place at decimal 4320 and the appropriate `SavedFor` field through
the returning tree. The paid trees use x26 as a twin flag.

For every first failure, including a new index exit, enter the
corresponding handler. HT2 at 142c sets the row byte, HT1 at 143c
sets the pair bit, HT0 at 8cd8 and the owner at 8ce8 append the
respective keys. Use the frame and write conclusion of
`SignLogWrite2752` with j < 15 < 26. At 1450 require the same
two saved counters, x2, the updated history of length j+1, and
the saved message, seed, marks and tables needed on continuation.
This cut follows the history update even on the last payment.

Replace the historical 26-slot retry split in `SignLogJoin2752.lean` at b27d74cd46.
Write i′ = i+1 and j′ = j+1.

| Condition | From 1450 through the final branch | Endpoint |
|---|---:|---|
| j′ = 15 | 3 ordinary | 136c |
| j′ < 15 and i′ + D·j′ ≥ N | 37 ordinary | 136c |
| j′ < 15 and i′ + D·j′ < N | 37 ordinary | Ready i′ j′ |

The long path takes four steps to 11cc, 21 for the old resume
span with its changed call, five inside 3bd4 and seven from 1220.
At 11d8 the link in x3 returns to 11dc. The helper loads the low
word of PAID into x4, shifts by 21 and subtracts it from N.
The subsequent setup restores x3 and x4. Since j′ ≤ 15 and
i′ ≤ N, all these operations and the unsigned comparisons have
their natural-number meanings. The 1368 test can overshoot by
as much as D. No ready-state equality is required on that exit.

## 3. Index invariant inside a paid tree

Prove a single family of local lemmas parameterized by the six
[call sites](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d96ca94d37d7c05a3872caac4ce6d086580c1d9f/docs/reduction/Uniform2754WorkerThreeLogCap2752.md#2-rv64-specification).
A root at f = x6 has children at f+64 and f+128. These addresses
differ by XOR 64, as required by Resume. Frame fields START, END, LIMIT,
MOD, LEFT, PARENT, STEP and CUR are unsigned words of four bytes
at offsets 0, 4, …, 28. Write c for one child's capacity and m
for the **root** MOD. For each child define A = START, L = LIMIT,
a(q) = A+32q and H(b) = L+4b.

| Tree | f | Left A / L | Right A / L | c | m |
|---|---|---|---|---:|---:|
| HT2 | 92040 | c0000 / 115d80 | 181260 / 1d6fe0 | 10988 | 90 |
| HT1 | 92040 | c0000 / 1086c0 | 162f30 / 1ab5f0 | 9270 | 78 |
| HT0 | 92040 | c0000 / 11c300 | 18f6c0 / 1eb9c0 | 11800 | 124 |
| Any owner | 101040 | 104000 / 163b40 | 1db550 / 23b090 | 12250 | 128 |

### Representation at a stable cut

1. END = a(n) with n ≤ c, L = a(c), and the half-open interval
   [L,L+512) belongs to the unused second list [L,L+32c).
   Both arrays and the live first lists are disjoint, aligned
   for their loads and stores, and contain no address zero.
   Prove the same separation from descendant storage, live
   control, callback scratch and persistent data for this launch.
   Release scratch between stages. In particular launches may
   reuse the same head addresses.
2. At a(q), q < n, the two limbs occupy offsets 0 and 8, the
   child links 16 and 20, and the label 24. It equals the low
   120 bits of the value reduced modulo m. For each b < 128
   form the increasing list of q < n with label b. H(b) holds
   the first address or zero. Offset 28 of each listed node
   holds the next address or zero. These are 32-bit pointers.
   Thus the chains partition [0,n), preserve order and cannot
   cycle. Every chain has length ≤ 256, and no two committed
   records on one side have identical full values.
3. Below these two children retain the old twin flags and
   deeper partner cursors. In paid search control x7 = 0.
   The Full branch goes straight to Miss. Prove batch, filtering
   and their reads of the old root-child TWIN fields unreachable.
   Preserve the deeper-twin veto in x26. HT3 retains the original
   storage and second pass.

### Four local proofs

**Initialize.** At 3be8 set x26 to zero. After r of 64 iterations
the first 8r bytes of each array are zero and the two store
pointers have advanced by 8r. Re-establish the empty representation
from arbitrary stale scratch on every launch.

**Insert.** At 3c54 only a child of f takes the indexed branch.
The pending entry is at END < L with the label installed and the
next word zero. It is still outside the committed list. After r
unequal comparisons x17 = 256−r and x18 names the link slot after
the rth visited record, initially the head slot. Compare both
limbs as needed. Equality or the 256th unequal comparison exits
to Miss. On a null link store the pending address through x18.
Until Saved advances END, use the representation of length n+1
with the END field still at a(n). Only then return to the stable
cut. A full twin must share the label. This accounts for a failed
insertion too, without an extra slot beyond c.

**Enumerate.** For STEP = 2t+e, e = 0 or 1, the next supply is
index t from side e, left first. Before supply the lengths are
(t+e,t). On return they are (t+1,t+e). The opposite prefix has
exactly t+e records. At 3c18 x20 points to the supplier. CUR zero
starts its opposite bucket. A nonzero CUR is the **address of
the link slot** at the previous partner plus 28. Its contents
may be zero. A match stores the next such slot in CUR and returns
with x16 = partner+32 to the old orientation code. Suspend with
the opposite list frozen. On a null link Advance clears CUR and
increments STEP. The lengths now satisfy the next pre-supply
relation. Thus each matched pair appears once, in the order of
the old filtered scan up to a local exit.

**Callback.** Preserve f, the current tree links, STEP, CUR,
both indexed lists, x7 and the x26 veto across a continuing
callback. Keep x2, the protected counters, history and saved
words of §2. The real caller link is in the control frame while
the three local calls use x1. The credit at control+16 starts
at M and drops once per offer before the judge. Prove the PAD
increment on each refusal and the exit on refusal fourteen.
An accepting hit also ends the search. No continuation can
refill the credit or restart a bucket.

Use the remaining suffix length for one bucket walk. For the
whole search, count each return of a new child slot, each
advance and each charged callback. A descent without a return
ends at a miss or descends strictly in the finite tree. Within
a deeper scan, the partner or earlier-entry pointer advances.
These facts reduce the repeated work to the counts in §4.

## 4. Segment ceilings

Use the instruction counts from [the cycle account](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d96ca94d37d7c05a3872caac4ce6d086580c1d9f/docs/reduction/Uniform2754WorkerThreeLogCap2752.md#3-deterministic-cycle-account).
For every unchanged window transfer the actual steps or fetch
equalities to the target image first. In particular
[Leaf.build](../../src/SignLogLeafBuild2752.lean) and
`Trace.fixed` refer to their own image. The [builder prices](../../src/LowerLeafBridge.lean)
give exact block counts and a bound on o+130b. Only with that
exact b can one subtract 130b from the cycle price.

| Segment | Blocks | Ordinary |
|---|---:|---:|
| Entry including HT3 | 609052 | 4289040586 |
| Scan through skip or Pay | 1 | 425 |
| HT2 | 2100738 | 718329201 |
| HT1 | 2210764 | 695328043 |
| HT0 | 1866859 | 671974160 |
| One owner, uniform over widths | 2746229 | 688266438 |
| **Sum of the four paid rows** | **8924590** | **2773897842** |

* For entry use C = 59570, P = 59749949. The block allowance
  is 2C + 35·13 + 412·22·54 + 1 including the seed. The ordinary
  allowance is 58P + 404(24C+6) + 35·100000 +
  412(1000+22·80·320) + 10^7. Scan uses 101+2+322 ordinary.
* For HT2, HT1, HT0 begin with the builder pairs (blocks, cycles)
  (570411,124854769), (917683,211107625), (570411,124854726).
  For the owner use at most 807293 ring calls and 87593 sites.
  The ordinary bound 123·87593 + 38·807293 + 200000 = 41651073
  fits 45051910. Each of at most 13504 menu calls has separate
  bounds of 49 blocks and 2630 ordinary from its instruction spans.
* For each search add 2C+M blocks and
  11(P−c²) + 2560·2c + 764C + 206M + 4000000 ordinary.
  Here C sums both children and all descendants, P sums the
  squared capacities of one child per sibling pair, and c is
  from §3. Charge at most 4c′² for the partner loop and
  7c′(c′−1) for the two earlier-entry loops of a deeper pair
  of capacity c′. At the two indexed children allow 256·10
  per pending record. The control and offer bounds are already
  split as 1024 = 764+2·130 and 336 = 206+130.
* Use the 4 million ordinary reserve per reached row for hits,
  paths and exits. In that row 14·65536 + 6058 + 10^6 + 80441
  fits, even assigning all common control, retry and pack to it.
  The four budgets therefore cover early failure at any stage
  and the success path.

| Row | C | P | M |
|---|---:|---:|---:|
| HT2 | 101064 | 144058636 | 1328199 |
| HT1 | 101520 | 108655362 | 1090041 |
| HT0 | 98224 | 162441248 | 1100000 |
| Owner, separate maxima | 63620 | 173287348 | 1150000 |

For each paid row R let `Start R u` include the incoming
path, caller link and preservation fields. Use 13c0 for HT2.
On success include the transfer to the next launch in the
current row. Include the ring, menu and pack through issue in
the owner row. Take `Following R` to be Start of the next row,
with the width selected by the decoded position, or Done at
the owner. A useful row target, with i,j and the place fixed, is

    Start R u →
      Seg (fun v => Following R v ∨ Cut (i+1) (j+1) v) u b_R o_R.

The failure arm includes the handler and the 1450 segment. Keep
the original Pay witness through all four rows. The last row
can stop inside Seg on successful issue.

Use `FixedSegment.bind` along the physical order, with
`weaken` for the unused suffix on failure. The resulting
ceiling includes a full rebuild on every paid visit. It needs
no credit from cache hits or from low probability paths.

## 5. Whole-run proof

`SignLoop.Registers.advance` assumes a constant limit and a
register for the used count. Here the limit moves and PAID is
in memory. Prove a counterpart of `Local.close` by induction
on N−i, generalizing j and the state. The same calculation works
for both components p of the plan. Let S, A, F be p.scan,
p.attempt, p.finish. Define

    Δ = A − D·S
    W(i,j) = F                                       if inactive
           = S·(N−i−D·j) + A + (14−j)·Δ + F          if active.

The differences Δ are 6902848 blocks and 1844338560 ordinary,
both nonnegative. Write B and O for W on the respective rows.
The induction goal is

    Cut i j t → Seg Done t (B i j) (O i j).

A reject cut closes by reject and weakening. In the active
case put n = N−i−D·j−1 and k = 14−j, so

    W(i,j) = S + T,     T = S·n + A + k·Δ + F.
    W(i+1,j) ≤ T,       A + W(i+1,j+1) ≤ T.

For skip the first inequality is equality if n > 0. For retry
the successor is active exactly when k > 0 and n > D. In that
case expand S·(n−D) and use D·S+Δ = A to get equality. Otherwise
the successor costs only F. These are natural-number identities.
Specializing the two price rows first leaves linear arithmetic
for `omega`, including n = D and k = 0.

Bind scan with the two T allowances as the **same continuation
budget** on both arms. On skip use the induction hypothesis
at (i+1,j). On Pay bind paid to the induction hypothesis at
(i+1,j+1). Weaken each result by its inequality above. Both
recursive calls decrease N−i, even on a retry that crosses the
new limit. At N−i = 0 only reject is possible.

Bind entry and simplify the two initial allowances. For either p,

    p.entry + W(0,0)
      = p.entry + S·(N−14D) + 15·A + F
      = p.total (2^22) 15.

The argument 2^22 is an accounting identity in `Prices.total`.
The actual initial x26 is 2^25. For example, a run with no
payments can consume all 2^25 scans. The resulting goal is

```lean
FixedSegment (s.image .sign) h Done (initialState s .sign x)
  (plan.blocks.total (2^22) 15) (plan.ordinary.total (2^22) 15)
```

Apply `FixedSegment.sound` at CYCLE_LIMIT. Combine the two
inequalities with `Nat.mul_le_mul_left ORACLE_QUERY_RISCV_CYCLES`
and `Execution.residual_add (execute_hashCharged _ h _ _)`.
As in `SignLoop.Checked.run`, rewrite with `s.run_compressions`
and `s.run_cycles`. Now `plan.cycles (2^22) 15` reduces to
48837822880 + 130·139844304 = 67017582400 < 2^36.
Use `execute_unfinished_steps_le` to exclude an unfinished run.
This yields the signing field of
[Submission.termination_of_cases](../../src/TerminationCases.lean).
Supply the independent keygen and verify fields as in
`termination_of_local_paths`.

The other wrapper [SignRetryLimits](../../src/SignRetryLimits.lean)
requires `Cycles.cutoff` and a specific bound
`ordinary r.compressions fuel slots` for the actual run.
Those premises need additional estimates on each run.
Use the direct two-component proof above. The cached-slot
probability theorem in that file also has different hypotheses.

## 6. Separate exhaustion lemma

For a good key, keep the prefix and refresh hypotheses of
[the probability proof](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d96ca94d37d7c05a3872caac4ce6d086580c1d9f/docs/reduction/Uniform2754WorkerThreeLogCap2752.md#joint-scan-and-payment-exhaustion).
At every active prefix assume that the continuing skip and
paid-failure choices, **including those that will hit a limit**,
have mass at most u and v times the incoming mass, with

    u = 1 − 123456/10^10,      v = 98704/10^18.

For example, it suffices to have selection between α−14·lastMax
and α, with conditional owner, HT0, HT1, HT2 failure rates at
most (1464148188, 2762775577, 3208758270, 39202061) / 10^18
including the bucket exits. The rate v counts retries per scan.
The machine bound above uses neither inequality.

Put r = 120001/120000 and t = 125000000. On the full natural
grid use

    Φ(i,j) = r^(i+D·j) / r^N + t^j / t^15.

Charge zero on issue. On either stopping edge Φ ≥ 1, including
a jump past the scan boundary. In the interior,

    u Φ(i+1,j) + v Φ(i+1,j+1) ≤ Φ(i,j),

since the first summand has multiplier r·(u+v·r^D) < 1 and
the second u+v·t < 1. Induction on N−i bounds the stopped
mass by the incoming mass times Φ. This uses conditional
inequalities and allows the successors to have different histories.

For the only large power, use scale L = 10^10. Start with
floor(Lr) and ceil(Lr). Square both integers 21 times, each time
dividing by L and rounding the lower down and upper up. Induction
preserves the enclosure of L·r^(2^k). The final endpoints are
388800976713416530 and 388964842016593626. Thus
38880000 ≤ r^D ≤ 39000000. Check the two multipliers with the
upper bound and use the lower bound for

    Φ(0,0) ≤ 1/38880000^16 + 1/125000000^15 < 0.0058 · 2^−395.

This gives a short alternative to summing over first crossings.
Carry the initial good-key weight when summing over marks.
Transferring this model statement to the signer still needs the
new image's selection, history, visit and issue agreement.

## 7. Check the arithmetic

From the repository root run

```sh
python3.11 -IB docs/reduction/scripts/Uniform2754WorkerThreeLogTermination2752.py
```

The [script](scripts/Uniform2754WorkerThreeLogTermination2752.py)
checks the root storage ranges and component bounds. It tests
both endpoints of each affine interval for every live payment
count and compares with a second maximization over the number of
payments. It also checks the directed powers and rational
inequalities given the four rates.
Instruction coverage, frame preservation and conditional row laws
remain separate proof obligations.
