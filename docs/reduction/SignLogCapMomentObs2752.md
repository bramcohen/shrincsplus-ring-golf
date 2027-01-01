# Run observations (CERT.3.2.7, hdet and hmono of hit_chain)

Lean: src/SignLogCapMomentObs2752.lean.

Fix a submission, sk and a message m. The table is g : D → BitVec 256,
and its hash is h_g = extend D ∅ g. The run is the signing image from
`initialState (sk, m)`. `runAt n g` is the evaluated n-step execution.

## Calls of a run prefix

`calls h p` lists the hash queries that p makes under h (Uniform2752.Asked).

* A map does not query: calls h (f <$> p) = calls h p.
* A query comes first: calls h (query q >>= k) = q :: calls h (k (h q)).
* **Prefix.** calls h (execute n s) is a prefix of calls h (execute (n+1) s).
  This is by induction on n, over all s, with the case split of
  `evaluated_execute_split`. A terminal step (fetch none, halt, rejected or
  unsupported ecall, failed ordinary step) gives `pure` at both fuels, so
  the calls are [] and []. A hash step gives q :: (the calls from
  writeHash s (h q)) at both fuels, with fuel n−1 and n. An ordinary step
  gives the calls from the next state at both fuels. Both close by
  induction.
* So for n ≤ T the calls at n are a prefix of the calls at T.

## Observation and determination

obsAt T g reveals g q at each q ∈ D with q ∈ calls h_g (execute T),
and hides all others.

* **Agreement.** If obsAt T g = obsAt T g', then h_g' q = h_g q for every
  q ∈ calls h_g (execute T). In D the reveal gives it. Off D both answer 0.
* **hdet.** Then, for n ≤ T, h_g' agrees with h_g on calls h_g (execute n),
  by the prefix. `eval_on_calls` gives runAt n g' = runAt n g.
* **hmono.** Take T ≤ T' and obsAt T' g = obsAt T' g'. Then h_g' agrees with
  h_g on calls h_g (execute T). `calls_on_calls` gives the same call list
  at T under both, so the two reveals at T have the same support, and on
  it g' q = g q. Hence obsAt T g = obsAt T g'.

The stage classes of `hit_chain` are then stageObs built from obsAt,
paired with a context that is constant in time (see the concrete chain).

## Hash context (SignLogCapMomentHashCongr2752)

The stop predicates of the fresh tail read the hash only at two points:

* ScanAt reads h at SaltWire.seed z (the lo/hi registers and Carry.saved).
  Ready and Cut go through ScanAt.
* StageEnd also reads h at SaltWire.index z h i (selectPhys). The index is
  `stream z (h (seed z)) i`, so it reads h only at the seed.

So two hashes that agree at the seed and at the scan index give the same
ScanAt, Ready, Cut, StageEnd and Stop. The lemmas are scanAt_congr to
stop_congr. The equalities are stated at `@Eq (BitVec 256)`, because a
hash equation at two symbolic queries sends the kernel out of memory.

The stage context of a sample is therefore (keyView, h(seed),
h(index i)). It is constant in time. The stage classes carry it
alongside obsAt, so hdet for the pair holds by runAt_det.
