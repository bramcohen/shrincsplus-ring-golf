# Honest side at 2,752: what is proved from the top statement down to the layer-0 row

**Status.** A reader's dependency map, from reading sources on main on 25 December; nothing was built for it, "no producer" means a text search found none, and one arrow is a type match by eye. It is a map of where proof exists, not a proof.

Key: **P** a theorem or definition on main; **H** a hypothesis with no producer found; **E** types that match by eye with no connecting lemma.

## The chain

```
certificate_2752_of_leaf
  P  certificate_of_paths
  P  security := security_of_leaf, from link, leaf, floor      each H; none involves the visit
  H  a : AverageEvidence                                        no producer anywhere
      H  key : Pr[lost sk] <= eK                                eK <= 2047/2^139 is needed
      H  failures = FailureEvidence.direct eT tail budget
          P  budget at eT = 1/2^395 (frames_only_budget), given that eK
          E  tail (all sk m, over CostBound.joint)  ~  gives_up_joint (one sk m, over withKeyEvent)
              P  gives_up_joint <= 1/2^395
                  P  RetryH.tail: the retry table at s = 1 - 1/120000, r = 1/10^10
                  H  cover: a run that outputs nothing gave up      or H sim (machine simulation), Checked, room
                  H  loaded, inBase, sep, RunReach
                  P  GiveUpSigning.signing : Signing
                      P  rates: skip part from the digest floor; retry part from
                          P  frame_le: pr retry <= ceiling j, given
                          H  fresh: a visit whose failure covers the frame's retry
                      H  Gate, whose fresh_visit supplies that visit
                          H  a concrete visit (none is built on main):
                              H  four rows (prefix, split, address, policy, init, short)
                              H  lower covers for rows 1 to 3
                              H  first : pr (row 0).short <= loss 0
                                  H  transport from the redrawn table coordinates to the per-node space, measure preserving
                                  P  on the per-node space: failed model search => shortage or refused inputs;
                                     shortage <= 23/2^36 + 2^-86 <= loss 0      (earlier judge only)
                                  H  machine miss => model miss; which judge the candidate's few-time search uses
                              H  the frame failure is covered by the visit's failure
                          P  Visit.le : pr fails <= sumShare < 1825541/10^12
```

## The one seam matched by eye

The failure tail the top structure wants and the bound that is proved have the same event and the same number, but condition on two different constants with the same body (draw the key event, run the signer, pair them); no lemma states they are equal, though unfolding should show it. The proved bound is also for one key and message with its own inputs, while the structure wants all keys and messages with one key-event bound.

## Where the numbers come from and how much room they use

- **1/2^395.** The exact retry table at 2^25 salts and 26 attempts, with skip weight at most 1 − 1/120000 and retry weight at most 1/10^10. Then 2^256 · 2^−395 = 2^−139, which is 1/2048 of the failure budget 2^−128, leaving 2047/2^139 for the key event.
- **Skip weight.** Needs selection mass at least 1/120000; the digest floor guarantees 123456/10^10. About 67.5% of the floor is used.
- **Retry weight.** The ceiling is 1320465/10^11 · sumShare + j · 683/10^16, at most 25814/10^15 for j < 26, against 1/10^10. About 25.8% of the room is used; sumShare could be roughly four times its bound before the retry weight breaks (the reader's arithmetic, not a theorem).

## Reading it

Every proved arrow below the average evidence exists. The average evidence itself, and each leaf marked H (the reach and gate structures with the visit, the loaded state, the give-up cover or machine simulation, the cost plan), has no instance for a 2,752 image. This is the honest-side counterpart of the missing image: most of these are facts about a program that does not exist yet.

**Later.** The `first` leaf has since been reduced in Lean to two named structures ([Uniform2752OwnerRow.lean](../../src/Uniform2752OwnerRow.lean)): `OwnerLink`, the measure-preserving transport with the event identifications, and `ScreenedLink`, the two rank lemmas for the screened judge that the candidate's few-time search uses. Given them, row 0's failure bound and the visit's first field are proved.

---

## The other half: the three inputs of the security statement

Same reader, same method. The security statement splits the query count into three ranges: below 3 uses `floor`; from 3 up to 2^127 + 2 uses `link` then `leaf`; above that it is trivial.

**The split between `link` and `leaf` has no content as stated.** The win probability they share is a free argument of the top statement; nothing fixes it. Taking it to be the machine experiment's own probability makes `link` hold by reflexivity and turns `leaf` into the whole claim. The docstring's intended value is the win probability of the kept service's game, but that game is typed at 2,754 bytes and an adversary at 2,752 cannot be given to it, so the intended value does not typecheck. `link` is exactly the field where the size issue recorded on the signer page ("Sizing the scheme side at 2,752") lands, and no other field has it.

```
link   machine experiment at 2,752  <=  winProb
  P  the transfer (machine probability <= ideal probability) exists inside two proofs, not as its own lemma
  H  an ideal program at 2,752: no 2,752 service or run exists
  H  outputs agree; ideal calls <= machine calls
  uses no probability room

leaf   winProb <= Q / 2^127 for 3 <= Q <= 2^127 + 2
  P  the pooled chain on main has exactly this conclusion, for the 2,754-typed service and adversary
  H  a 2,752 service (same wall as link)
  H  the price hypotheses, the receipts and the local-match input, all for a concrete service
  room: the batched pair 5,990.416813 against the pool 6,237.8397285, about 96.0% used (2,754-tree prices)

floor  machine experiment at 2,752  <=  Q / 2^127 for Q < 3
  P  if key generation always makes at least 3 calls, the probability is 0
  H  that call floor for the 2,752 machine programs
  closest: the 2,752 key generation run already carries "at least 3 compressions", and the key evidence is already
  an argument of the top statement; missing is a bridge from the experiment's call count to the run's compressions
  room: all unused (0 against Q / 2^127)
```

## All unproduced leaves, by kind

**Facts about a 2,752 program image** (cannot be proved until one exists): the key and machine evidence, the average-sign model, reach, loaded state, base and separation facts, the give-up cover or the machine simulation, the cost plan, the layout facts; the machine side of the layer-0 row; output and call agreement for `link`.

**Mathematics that could be proved now:** that the two conditioning constants of the seam are equal; the lift from one key and message to all; the concrete visit (four rows, lower covers, the measure-preserving transport); the rank lemmas for the screened judge; the cover of the frame failure by the visit's failure (believed to be about the signing model, not confirmed); the key-event bound once the key event is chosen; the bridge from the experiment's call count to the run's compressions; the transfer lemma extracted on its own.

**Definitions that do not exist yet** (needed before the mathematics can be stated): an ideal program and service at 2,752; over it, the local-match input, receipts and coupling; the 2,752 versions of the price hypotheses, which are computations over 2,752 tables.

The reader's recommendation, adopted as an item: pin the win probability in the top statement's signature to an experiment over a 2,752 ideal program, or say in the glue that the split is not yet meaningful.

