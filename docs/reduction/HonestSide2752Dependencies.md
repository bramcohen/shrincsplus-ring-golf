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

---

## Follow-up checks on the "provable now" list (same reader, 25 December, nothing built)

- **The lower covers.** The cover plug is parametric with no concrete instance. Its inputs are per-site reads, the full joins, a packing condition and an inclusion of the failure event; a companion module reduces the inclusion to a small structure of tree facts, which its own header says need the real tree construction that main does not contain. These are model and tree facts, not image facts.
- **The call floor.** Provable from lemmas already on main, with nothing blocking: the experiment's call count is by definition the number of oracle queries of the run, the key generation evidence's "at least 3 calls" is about the same count after one lockstep lemma, and so `floor` needs only the key evidence the top statement already takes. (The run's compression count is a different, larger number and is the wrong one to use.)
- **The seam.** The two conditioning constants have identical binders and bodies; equality should hold by reflexivity. The real seam is the lift from one key and message to all.
- **The frame-failure cover: the pointwise form is the wrong statement.** No image term enters it; it is mathematics about the model visit. But a header already on main argues the pointwise form fails: a stage can read coordinates locked by earlier failures, and on tables where those are bad the retry happens for every redraw, which would force the visit's failure probability to 1. The reader agrees with that argument provided such ready states exist, which was not checked; the numeric side of the header's argument has a slip (it quotes the visit bound as 1.83e-12 where the theorem gives 1.83e-6) and does not stand. Two replacements exist on main (an averaged form with the rate as a parameter, and a form requiring the footprint to avoid locked coordinates); neither is connected to the visit or the rates yet. So in the chain above, the `fresh` hypothesis and the gate field that supplies it should be read as "to be restated", not "to be produced".

## The frame cover, read closely (same reader, nothing built)

**The consumer needs only a probability bound, and that route already exists on main.** The retry rates use the pointwise cover only to obtain "expected retry of the frame at most 1/10^10" per ready state. A parallel chain on main takes that averaged bound directly as its hypothesis and reaches the same 2^-395 tail; the old pointwise gate implies it. So the chain at the top of this page should be read with the averaged hypothesis in place of `fresh`, and the weakest form at the current numbers is the averaged bound at the flat rate 1/10^10 (about 3.9 times the proved ceiling), which would be a signature change, not new mathematics.

**It is still a bound per ready state, and the ready-state condition does not exclude the bad tables.** A fresh stage can read three kinds of coordinate that the frame holds fixed: key-event coordinates in the base, the seed, and coordinates in the footprint of an earlier failed place. The ready condition says earlier places failed (which, if anything, selects tables where shared values are bad), and says the key event did not happen (which helps only if the key event is defined to contain every base configuration that makes a fresh stage fail); the seed is unconstrained. If all places read one bad fixed coordinate, the bound fails (selection mass about 1.32e-5 against 1e-10). Whether real visits share such coordinates cannot be determined from main, since there is no 2,752 visit; shared upper-tree nodes would be exactly such coordinates and would become a design obligation on the key event.

**Three disjointness hypotheses are the ones that matter** (footprint misses the base, misses the seed, avoids earlier failures' footprints). Nothing on main makes any of them hold, and the route from them to the bound goes through building the concrete visit. Averaging over the ready state as well would change the rate interface, not just a hypothesis.

**The lower covers' underlying lemma** is complete as a term. Its residual event is a real collision of packed values at one join, bounded by 2^33 / 2^119 = 2^-86; everything about the real tree stays in its hypotheses.

## What a place's run reads, in the existing model, and what that asks of a 2,752 signer

Same reader; part checked directly and part taken from a helper's inventory; the last subsection is inference, not theorem. Nothing built.

**Reads by family.** A place is four leaf indices, one per layer. Its four stages are the four searches. Each search reads the search nodes of one tree and a carry, which is the sibling leaf of the next layer's tree, computed from chain, fold and leaf queries plus pseudorandom coefficient queries shared by the twelve leaves of a group.

| Read | Depends on the place through |
| --- | --- |
| few-time search nodes | the whole place (private) |
| layer-0 carry and first search nodes | the upper three indices (shared by 512 places) |
| layer-1 carry and second search nodes | the upper two indices |
| layer-2 carry and third search nodes | the top index |
| third carry | a key-tree leaf and its coefficient group; all places read the key tree |
| seed, message, stream | nothing (place-independent) |

The existing selection rule already uses this: a fresh place has new upper-three indices; a failure at the second or third stage blocks every place sharing the corresponding ancestor; failures at the first two stages block nothing further.

**Key generation** computes the key tree with the signer's own leaf routine, so the third-stage carry and the common top table are the two things signing shares with it. Everything at layers 0 to 2 is signing-only.

**The key event has no concrete definition on main**, only the trivial instance. Prose documents the intent: the key event is key generation's own top search failing; upper-tree failures per message are charged in the per-message tail, not the key event.

**Consequences (inference).** Of the three disjointness hypotheses, the seed one is plausible; the other two are false for the old design as stated. A fresh place can share its layer-1 tree with an earlier place that failed at the first two stages, and then read the same coefficient queries; and the third-stage carry is a key-tree read. The remedy is not to assume disjointness: the carry enters the gate only through its residue, and every residue has the same accepted mass, so the failure probability over the redrawn coordinates does not depend on the fixed values. That is the averaged form's shape. Open: whether the shared coefficient group biases anything beyond the residue.

**What this asks of a 2,752 signer:** discharge the averaged bound from "accepted mass is independent of the carry residue" (or else block on the first-stage carry tree, or make coefficient groups per leaf); treat the key-tree read at the third stage through the averaged form conditional on the base; keep the seed out of the visit. A fresh salt gives disjoint footprints below the first-stage carry; above it, reads go through shared ancestors. Whether the 2,752 tree keeps this geometry was not checked.

**Follow-up on the open question above (same reader, nothing built).** Everything in a fresh place's stages that depends on the shared coefficient queries (the carry and its residue, the tips of the other leaves, the scan addresses and policy state) is prefix data. The row bound on main is proved separately for each prefix, for every address embedding, policy and initial state, and is exactly equal across requested carries, including a carry chosen adaptively from earlier answers. In the averaged form the shared queries have already been answered, so they are constants under the expectation and conditioning on the earlier failure does not enter. The remaining obligation is structural: for each stage, the place's scan queries are pairwise distinct and disjoint from the already-asked queries and from the place's own coefficient and tip queries, so that the scan answers lie in the redrawn coordinates and everything else in the prefix. Whether that holds (wire addresses of scan queries against the asked set) has not been traced. The same applies to the third stage against the key tree; there a failed third-stage leaf is never retried, and failures at the first stage block nothing, so the first two rows rest entirely on this.

**The address fact, traced (same reader; some citations through a search helper, nothing built).** A stage's scan queries are the node queries of that layer (kind 2 at wire layer one below the stage, ring kinds at layer 0) and the offers (tag 4), each carrying the 40-bit place code of that layer. (i) Against the same place's coefficient, chain and leaf queries: disjoint by tag or kind. (ii) Against key generation: requests by tag, chains and leaves by kind, top-search nodes by the layer field (3 against at most 2); its layer-3 offers against third-stage offers were not traced. (iii) Against a failed place: if the layer position differs, disjoint by the index fields; if it is the same, every index field agrees and only the two child labels can differ. Those labels are the lower stage's outputs, so equality is a collision of two 128-bit label pairs. The redrawn coordinates of the averaged frame are exactly the complement of the locked set (base, seed query, feet of failed places). So the freshness hypothesis is not provable as a structural fact in the same-position case; the suggested form is disjointness unless the labels coincide, with the coincidence probability charged per failed place.

**Correction to the paragraph above (same reader, producers re-read).** The same-position case is not a collision. A stage's tips are all leaves of the lower-layer tree indexed by the layer position, and the internal labels, the offers and the carry are functions of those; so for stages above the owner stage two places with the same layer position issue identical queries with identical outcomes. Three cases for a failed place f sharing the position at stage l: f failed at l, then the fresh place fails there with certainty, and selection already pays for it (blocked at stages 2 and 3; at stage 1 the reuse charge, 683/10^16 per failed place, already in the ceiling); f failed later, then stage l was passed and repeats as a pass, harmless but contrary to the disjointness hypothesis as written; f failed earlier, then f never ran stage l (provided its footprint stops at its failing stage, unchecked). The hypothesis to prove is therefore disjointness except at a shared passed stage, with no added probability term. Key generation issues no offer queries, so the case left open above is closed by tag.

**Footprints, and what a stage reads before it searches.** On main `foot` is a field, not a definition: its only axiom is a lower bound (a failed run's calls lie in its foot), so whether a failed place's foot stops at its failing stage is a property of the chosen foot, not a theorem. The natural choice (the calls of the run up to its stop) does stop there, and the one concrete instance on main is of that kind. `Stage` has no order, so a hypothesis phrased as "an earlier stage" needs a rank function first. A decode of the existing signer shows the order of reads in one attempt: the top tree is built once before the scan; each stage then reads exactly one leaf of the layer above before searching, the neighbour of the signing leaf, whose residue is its target carry. A failed ring search has read the layer 0 neighbour only; a failed layer 0 tree search has also read the layer 1 neighbour. A wire that sends the leaf siblings whole and takes the carries from the top quotient would remove those reads from before the searches.

**The weakened footprint condition (an auditor's reading, 26 December, not machine-checked).** Two findings. First, the shared passed stage of the correction paragraph never arises for the places the condition quantifies over: a selected, unused place that shares a position with a failed place at a passed or the failing stage is already blocked or used, so a form exempting those stages is equivalent to the stated one and buys nothing. Second, the traced read order breaks the stated condition in a different way: a run that fails at a stage has already read one leaf of the layer above (its carry), which sits with the next stage's search, one stage ahead, and selection allows that overlap. So the stated condition is likely false for the natural footprint. The proposed replacement asks only that each stage's scan queries (node queries one layer below and the offers, with that layer's place code) miss the failed places' footprints. It needs a new scan map per stage, a row-cover lemma with that weaker premise (the row bound holding with the prefix data fixed, which the per-prefix argument above supports), a rank on stages, and the hypothesis that a footprint stops at its failing stage. It adds no probability term. All consumers of the averaged form close unchanged; only the first link of the producer chain changes. **Settled from the image (one reader's disassembly, 26 December):** it does. The carry read of the stage for layer l is the leaf (layer l + 1, this message's tree address at layer l + 1, signing leaf xor 1); the next stage builds and searches exactly that tree and takes that leaf from the store instead of deriving it again (the leaf group's coefficient buffer is reused too). So the overlap is real, the stated condition is false for the natural footprint, and the scan form above is the statement to prove.

**Scan form in Lean (26 December).** [Uniform2752FreshScan.lean](../../src/Uniform2752FreshScan.lean) states the weakened footprint condition (only the next stage's search queries need miss the locked set) and proves that it, with three companion conditions (the scan misses the base, misses the seed, and the row bound holds with the prefix data held fixed), gives the same pointwise fresh-visit bound the downstream modules use. The scan sets are a parameter. [Uniform2752FreshScanRank.lean](../../src/Uniform2752FreshScanRank.lean) then proves the footprint condition from two named conditions: a footprint holds scan queries only of stages up to its failing stage, and a position condition (a place at another position, not excluded, has scan sets disjoint from the other's footprint at stages up to the failing one). Selection constrains only positions, not query sets, so the second is a real input, a fact about how queries are addressed. Its stated satisfiability (empty scan sets) is vacuous; a meaningful instance needs the scan sets of an image. Open: the row bound in scan form, the scan sets from an image, the rank, and these two conditions for them.
