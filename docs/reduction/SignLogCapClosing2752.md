# CERT.3.2.7 — Closing a failed fresh stage at the signer limit

**Result on paper.** The limit exit adds exactly zero compressions. The
owner price needs no closing allowance. The physical result already has
a termination proof. The remaining work here is to apply it to the
evaluated trace at the failure time.

## Approach

Use the physical endpoint of the failed stage, even if the trace records
no next ready state. Split the evaluated run there and use the existing
rejection segment for the entire suffix. The signing image in
[Images2752](https://github.com/bramcohen/shrincsplus-ring-golf/blob/752b4c1cabb80f68be7993ab50bab8ba8622f7c9/src/Images2752.lean) is `SignerLog.image`.

## Estimate

Estimated closing cost before decoding the image is zero blocks and at
most three ordinary cycles, from the type of `LogCap.reject` in
[SignLogCapGuard2752](https://github.com/bramcohen/shrincsplus-ring-golf/blob/752b4c1cabb80f68be7993ab50bab8ba8622f7c9/src/SignLogCapGuard2752.lean).

## Worked argument

### Image and termination evidence

Measured by extracting the words from [SignLogCode2752](https://github.com/bramcohen/shrincsplus-ring-golf/blob/752b4c1cabb80f68be7993ab50bab8ba8622f7c9/src/SignLogCode2752.lean)
at `752b4c1cabb80f68be7993ab50bab8ba8622f7c9`. The parameters below
come from the source definitions. In the zero-based packed list of
`blocks 32 64`, take element 3, shift right by 32 times the lane number
and keep the low 32 bits. Lanes 24 through 29 give the six words of
[exitCode](https://github.com/bramcohen/shrincsplus-ring-golf/blob/752b4c1cabb80f68be7993ab50bab8ba8622f7c9/src/SignGateCode.lean) at 0x1360. The last three are

| PC | Lane | Word | Effect |
|---|---:|---|---|
| 0x136c | 27 | 0x00100293 | ADDI x5, x0, 1 selects halt |
| 0x1370 | 28 | 0x00100513 | ADDI x10, x0, 1 selects failure |
| 0x1374 | 29 | 0x00000073 | ECALL stops with failure |

[LogCap.installed](https://github.com/bramcohen/shrincsplus-ring-golf/blob/752b4c1cabb80f68be7993ab50bab8ba8622f7c9/src/SignLogCapInstalled2752.lean) supplies
`installed.exit`, the code-window proof for this exact image. For any
hash function h and state t at 0x136c, `LogCap.reject installed.exit h t pc`
constructs `FixedSegment SignerLog.image h Done t 0 3` by two ordinary
steps and a closed stop. [Done](https://github.com/bramcohen/shrincsplus-ring-golf/blob/752b4c1cabb80f68be7993ab50bab8ba8622f7c9/src/SignLogCapTermination2752.lean)
is constantly false. Thus [FixedSegment.sound](https://github.com/bramcohen/shrincsplus-ring-golf/blob/752b4c1cabb80f68be7993ab50bab8ba8622f7c9/src/VerificationFixedHash.lean)
applies at **every** residual fuel. Its first projection bounds the
natural compression count by zero. This proves exact equality to zero,
including at fuel 0, 1 or 2. With at least three instructions available
the two additions and the stop take exactly three cycles, as follows
from the step proof and [evaluated_halt_failure](https://github.com/bramcohen/shrincsplus-ring-golf/blob/752b4c1cabb80f68be7993ab50bab8ba8622f7c9/src/EvaluatedHalt.lean).
These are exact instruction counts derived from the measured words,
not wall-time estimates.

### From the endpoint to the charge

Let k = i + 1 and q = j + 1 for the paid failure. Take the actual
state t at time m ≤ L with `LogCap.Cut ready k q t` and
`¬ Active k q`. This covers q = 15 and k + 2²¹ q ≥ 2²⁵, including
equality and overshoot. For the concrete ready predicate,
[Ready.active](https://github.com/bramcohen/shrincsplus-ring-golf/blob/752b4c1cabb80f68be7993ab50bab8ba8622f7c9/src/SignLogCapState2752.lean) rules out the first
disjunct of Cut. The second gives t.pc = 0x136c. This reasoning needs
no information about the registers left by the failed stage.

Write C(n) for [runBlocks](https://github.com/bramcohen/shrincsplus-ring-golf/blob/752b4c1cabb80f68be7993ab50bab8ba8622f7c9/src/SignLogCapMomentTrace2752.lean)
on the fixed sample, using the same oracle throughout. Write L = m + d.
If the prefix is unfinished, `split_compressions_unfinished` gives

    C(L) = C(m) + compressions(execute from t with fuel d) = C(m).

The execution on the right is evaluated with the same hash function.
If the prefix is already terminal, `split_compressions_terminal` gives
the equality directly. These are the two split rules used by
`runBlocks_mono`. No lower bound on d is needed.

For the non-live trace branch, `liveAt k x = none`,
`Cuts.segment_fee` with `runBlocks_mono` gives
[feeAt](https://github.com/bramcohen/shrincsplus-ring-golf/blob/752b4c1cabb80f68be7993ab50bab8ba8622f7c9/src/SignLogCapMomentTraceData2752.lean) at k equal to C(L).
Subtract the same prefix count P on both sides. In the notation of the
[tail branch](https://github.com/bramcohen/shrincsplus-ring-golf/blob/032527b05172adb6829d5fd7d8203d2d98b50223/src/SignLogCapMomentPrefix2752.lean),
`tailCost` is therefore C(m) − P. Only the suffix after m contributes
zero. Blocks spent getting to m remain charged. The stopped continuation
has multiplier one.

### Scope of the handoff

The physical Cut above is distinct from `Cuts.cutAt`, which searches
for a ready state. A missing trace cut alone supplies no PC. Conversely,
inactivity at q alone does not exclude an earlier ready witness at j.
The caller must connect the failed stage endpoint to the run and establish
the non-live trace branch (or separately handle a live successor).
The equality above supplies the closing part of
[tail_chain](https://github.com/bramcohen/shrincsplus-ring-golf/blob/032527b05172adb6829d5fd7d8203d2d98b50223/src/SignLogCapMomentChain2752.lean)'s
`hfail` when the stage blocks use the same prefix subtraction.
The continuation inequality and the rest of the fiber bound remain
separate obligations. This note adds no Lean proof or build result.
