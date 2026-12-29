# Deleting tables for the security game

## Approach

Use [ReaderTop §1](ReaderTop2752.md) with a weaker test on the
same extended table. Keep a table precisely when the shared loss flag
is false and every sign run returns a signature. Key generation still
runs inside the game. A retained win implies it returned a key, since
[after](../../src/Uniform2754FinalGame21.lean) returns false otherwise.
The test makes no assertion about verification of honest signatures.
Completeness remains a separate obligation for the full certificate.

## Estimate

Assuming the shared loss bound 717/2^142 and a per-message probability
at most 1/2^395 of no output with loss false, rejection costs at most
717/2^142 + 2^256/2^395 = 725/2^142 < 2^−132. Both probability bounds
remain inputs.

## Proof

Fix the secret before sampling. Include in D the game footprint, seed
sites, the footprint of the loss run and the footprints of the joint
loss and sign runs for every message. At a rejected table either the
loss event holds or some message witnesses the joint event. Eager
evaluation preserves each of these probabilities. Sum over Option
Message, with the empty index for loss. Thus the mean of the rejection
indicator under a uniform assignment on D is bounded by the stated sum.

Let w be the win probability at that assignment and v equal w on
retained tables and zero elsewhere. Since w lies in [0,1], it is bounded
by v plus the rejection indicator. Average, apply the installation
inequality to v and average over the secret. In the installed experiment
run the test and the continuation on the very same refreshed table.
The rejection charge was taken under the original uniform law. No bound
on the probability of rejection under installation is used.

## Lean

[KeyAndIssues](../../src/KeyAndIssues2752.lean) proves the union step.
[ReaderTestTransfer](../../src/ReaderTestTransfer2752.lean) abstracts
the bounded rejection test. [ReaderIssueMachine](../../src/ReaderIssueMachine2752.lean)
specializes it to the actual game. Identifying and bounding the resulting
installed win remains downstream.
