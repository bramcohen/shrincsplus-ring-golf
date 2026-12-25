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
