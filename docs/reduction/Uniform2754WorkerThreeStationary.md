# Resampling at a fixed history of the signing loop

**Paper proof, unrefereed. Items 17a and 17c.** At a fixed
history we can redraw the current salt answer and the outside
coordinates of the selected visit. This preserves the uniform
mean. A later permitted redraw preserves the history, the
decision to continue and the charge already paid. As a result
the estimates for exhaustion and exponential cost can both use
one local average over a fresh pair of draws.

The proof below uses the average form of the visit hypothesis.
It also records how far the argument goes if the address rules
have only been proved on the good key event. The
[numerical bounds](Uniform2754WorkerThreeRetry.md) use the
same hypotheses. Neither argument establishes the address
rules, local prices or visit law for a machine image.

## 1. The finite inputs

Fix a key, message, loaded signing state and a finite table D.
Use N=2^25 attempts and 26 rejection slots. Let g be a uniform
table on D with the usual fixed default outside D, and w an
independent uniform tape of N words. Write x=(g,w). All words
here have 256 bits. The seed lies outside the message family.
The salt indices are the consecutive indices selected from the
seed. We assume D includes the pool of the fixed state.

This is the product space in [`tapeRefresh`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/RefreshWire2752.lean).
The equality from the original one-table space is for functions
of the hash **with the message family hidden** and the salt
tape. Fixing the outside answers fixes the seed. The N message
indices are distinct since N≤2^64. Their answers give the tape
and the unused message answers integrate to one. In particular
one cannot also supply the old answers at the same message
indices as extra independent inputs.

Use [`RunReach`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/Uniform2752GiveUpRunReach.lean) with sets
B, F(p,t) and U(p) for `base`, `foot` and `full`. Every actual
outside call in D of a visit at p belongs to U(p). If the visit
fails at stage t, each such call belongs to F(p,t). For reads
outside D the common default suffices. Assume
[`GateCore`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/Uniform2752GateAvg.lean). The key test `lost`
reads outside the message family and, within D, only B.
Write G(g) for the event that it returns false. At a hash
passing the test, `family` allows the visit to use the current
and earlier salt answers. It excludes later answers and all
other message queries. These are assumptions on addresses.

Let h be the list of failed (place,stage) pairs, newest first.
For a digest b, write d(h,b) for `Digest.select`. Set

    L(h) = B ∪ {seed} ∪ ⋃_{(p,t) in h} F(p,t)
    K(h,b) = D                               if d(h,b) is absent
             L(h) ∪ (D ∖ U(p))               if d(h,b) = p.

All sets of coordinates are restricted to D. These are exactly
`lockedRun` and `keepRun`. The distinction matters. L is what
must survive a change before the visit. K is what stays in
place during one particular resampling. Only L is required to
grow along the history.

With r attempts and l slots remaining, [`ReadyStrong`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/Uniform2752GiveUpReady.lean)
requires |h|+l=26, r≤N, G(g), and an established history.
For each entry (p,t) there is a witness n′ with r≤n′<N. With
the older entries as history, the answer at N−(n′+1) selects p,
and the actual visit on the restored table fails at t. All
witnesses use the same r as lower bound. We need no extra
ordering of those witnesses. Write x∼ᵣy when the tables agree
on L(h) and the tapes agree at every index below N−r.

## 2. Stationarity, with the index fixed

At a live step use the **pre-step** counters (n+1,k+1).
The current index is i=N−(n+1), the first position outside the
retained tape prefix. Fix n,k,h. For an independent uniform word
b and independent uniform table u, set

    w′ = w[i ← b]
    g′(q) = g(q) on K(h,b), u(q) elsewhere
    R(x,b,u) = (g′,w′).

Then x∼ₙ₊₁R(x,b,u), and for every real function J,

    E_{x,b,u} J(R(x,b,u)) = E_x J(x).                         (1)

On (g,w,b,u) exchange w[i] with b. Next exchange g and u
coordinatewise outside K(h,w′[i]). This second exchange reads
its control from the new tape entry, which it leaves fixed.
Each exchange is an involution. Undo the outside exchange
first, then undo the tape exchange. The four-variable map is
a permutation whose first two outputs are R. This proves (1),
even when different answers keep different numbers of words.

For the paid loop w is part of the state and b is the current
draw. At **each fixed b**, the outside exchange alone gives

    E_{g,u} J(g′) = E_g J(g).                                  (2)

These are [`refreshMean` and `paintMean`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/Refresh2752.lean).
They are uniform identities before imposing a prefix. A choice
of K based on an inspected answer of g would need its own
proof. Here d depends only on the fixed history and b.

## 3. Prefix weights and zero mass

A prefix weight W is nonnegative. At every x with W(x)>0 the
history must be ready and W(y)=W(x) for all x∼ᵣy. In the paid
case the variable is g and the tape is fixed. W can include
past exponential charges.

For (1), W(R)≥W(x) everywhere, with equality on the support of
W. Their means agree by (1). Every atom in
the product has positive mass, so the nonnegative difference vanishes
everywhere.
The same reasoning applies to (2) separately at each b.
Applying (1) or (2) to W times a test function now gives

    E_x [W(x) J(x)] = E_x [W(x) E_{b,u} J(R(x,b,u))]
    E_g [W(g) J(g,b)] = E_g [W(g) E_u J(g′,b)].

The identities include zero weights and arbitrary real prices
on the finite space. It requires no division by the mass of a
history. See [`PaidLoop.Access.resample`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/PaidPrefixRefresh.lean).
For the two indicators [`RetryPrefix.Access.weighted`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/RetryPrefix2752.lean)
also obtains the needed inequality by using the complement of
the indicator.

## 4. A common frame for rates and prices

Compare R with the [frame](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/RefreshFrame2752.lean) built
using the same b,u. The frame keeps only L(h) outside, fills
its complement from u, and shows the tape only through i.
Both tables still pass the key test when starting at a ready
point. This follows from `GateCore.good_free` on B and
`GateCore.good_table` on restoring tape entries. Their seed,
salt indices, and tape through i agree.

For d(h,b)=p the two outside tables agree on

    L(h) ∪ (D ∖ K(h,b)) = L(h) ∪ U(p).

All outside calls of **the frame run** belong to that union
or use the common default. For message calls,
`family_part_core` applied at the full redraw puts every
queried position at most i. The premise for this use of
`family` holds on the restored good table. The frame hides
the future, but the footprint of the visit with the fixed
arguments includes the calls made under that hidden hash.
Equality on the calls of one run suffices by induction down
its query tree. Thus the selectively redrawn step has the
frame decision, including the stage. An absent selection skips
on both sides. See [`RunCovers`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/Uniform2752RunCovers.lean) and
[`eqFrame_run`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/Uniform2752RunFrame.lean).

The paid step [`bridge2`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/Uniform2752PaidBridge.lean)
starts at state (h,w). It writes b at i and uses the overlay
that exposes the tape through i. This hash agrees with the
restored hash on all outside entries and on the same prefix.
At each good g, `visit_eq_attempt` therefore identifies the
paid decision with the restored attempt, carrying w′ into a
continuing state. More precisely, the proof of that lemma uses
its all-hash `family` hypothesis once, at the restored table
of (g,w′). There `GateCore.good_table` supplies the premise
of `GateCore.family`. The same proof works for g′ since the
redraw preserves B. This proves the needed identity on
good tables. The cited Lean statement asks for more.

The tariff is

    c(h,b) = T.skip                 if d(h,b) is absent
             T.fee(p,b)             if d(h,b) = p.

It is identical at g, g′ and the full frame. In particular
the draw used to classify issue, retry or skip is the draw
whose price is charged. The equality extends to any charge
proved equal on these runs. A new charge depending on a trace
would require that additional check.

## 5. What the next step retains

Suppose the restored attempt on x continues. There are exactly
two cases.

| Decision | New counters | New history h′ | New information needed outside |
|---|---|---|---|
| skip | n,k+1 | h | none |
| retry at p,t | n,k | (p,t) followed by h | F(p,t) |

The old witnesses still satisfy their index bounds at n.
A retry supplies the extra witness n, and the count of failed
entries plus the slots left stays 26. The table did not change,
so the key event persists. This proves readiness at the new
state as in `readyStrong_next`.

Now allow any change preserving L(h′) and the first N−n tape
entries. The old protected set lies in L(h′). The retained
tape now includes **both** all old entries and position i.
Thus the seed and digest agree. In the retry case all actual
outside calls on the original failed visit lie in F(p,t) or
use the common default. The message calls are through i.
Agreement on this run preserves the failure stage itself.
In the skip case selection alone determines the result. Hence
the entire continuing decision and all earlier observations
are unchanged. This gives
[`Free.previous`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/RefreshWire2752.lean),
[`Free.step_run`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/Uniform2752RunFrame.lean) and
[`moves_avg`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/Uniform2752FreshVisitAvg2.lean) for
[`candidate_strong_avg`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/Uniform2752GateAvg.lean).
No condition after issue is used.

For the paid step one must first justify the write from w to
w′. Every witness n′ at pre-step fuel n+1 has n′≥n+1.
Its own digest index is

    N−(n′+1) < N−(n+1) = i.

Every message read of that failed visit has index below
N−n′≤i. Its outside table is unchanged. The selection and the
failed result therefore persist for each witness. Induction
over h gives the [tape argument](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/Uniform2752PaidFacts2Tape.lean)
using `family_part_core` in place of `family_part_gate`.
This proves readiness for (g,w′) with the old counters before
using the restored attempt.

Apply the preceding retention argument on (g,w′). A paid
successor keeps w′ in its state. A later permitted change
from g to y preserves L(h′), so comparing (g,w′) to (y,w′)
preserves the full decision. The table y is good because it
agrees on B. The local overlay comparison of §4 applies also
at y, giving equality of the lifted decisions. Returning to
the state before the write, (g,w) and (y,w) agree on the
old protected set and tape. The charge c(h,b) is the same.
This proves the `Moves` field of
[`PaidLoop.Access`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/PaidPrefixMoment.lean) for
[`access2Avg`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2b79b44839b692d6888fb5a65e2cae96b94cb03c/src/Uniform2752PaidFromAvg.lean).
It uses the structural fields of `RunJobAvg` alone.

## 6. Passing to each successor

Split the expectation by the finite image of the whole
decision. For exhaustion the new weight for a continuing
decision d is W times its indicator. For cost, first fix b.
With z the exponential price per block, take

    W_d(g) = W(g) · z^c(h,b) · [paid decision at g,b equals d].

In either case a point of positive new weight was ready and
made the indicated move. Section 5 gives successor readiness
there and preserves the old weight, the indicator and, where
used, the charge under every permitted successor change. Thus
each new weight is a prefix weight. This is the content of
the two `descend` lemmas. The argument also permits a charge
varying within a decision cell if each later permitted change
preserves the charge at its own starting point. In particular
one need never form a product of an average charge and an
average future price.

## 7. A finite check with varying retained sets

[RetryDraws](scripts/Uniform2754WorkerThreeRetryDraws.py) uses
three ternary outside entries and three ternary tape entries,
two slots and a block price of two. Entry zero passes the key
test at digits zero and one. A zero draw or a previously failed
place skips at cost one. A new place b costs b+1 and fails
exactly when its entry is less than b, recording that entry
as the stage. Only this selected outside entry is redrawn.
At either zero counter the loop spends no further blocks.

The script checks the inverse of the two exchanges on
531,441 inputs. At fixed paid prefixes it checks 32,805 draws,
including the full-frame comparison, and 1,112 continuing
comparisons with the successor coordinates retained. It then
compares two calculations. One runs the whole loop with the
original table and tape. The other computes the two recurrences
with fresh digits and multiplies by the mass 2/3 of the good
event. Both give

    E[1_G · exhaustion] = 64/243
    E[1_G · 2^(blocks)] = 1168/81.

Run from this directory with assertions enabled.

```sh
python3 -IB scripts/Uniform2754WorkerThreeRetryDraws.py
```

The finite example tests the indexing and conditioning. The
general argument uses the address and history hypotheses in
§1.
