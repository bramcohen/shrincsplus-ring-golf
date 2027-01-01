# The installed A5 cover in the capped tail estimate

Paper, pending review. The two image inputs of cap_tail_lt can be supplied
for the same SignerLog.sub, TargetStages.visit and TargetStages.S. This leaves
the active row producer as an explicit hypothesis. No change to the 15-payment
driver or the marked missing-root event is required.

For fixed sk and m, form CapStageModel.ofLocations as follows.

1. Supply tailLoaded and the four stage guards stage3 through stage0. Both
   permitted predicates exclude word tag 3 and require any classified row
   to be the given address. At indices 3, 2, 1 and 0, evaluation gives the same
   top, suffix, branch and leaf addresses on either side.
2. Use compose, ok3, ok2, ok1, carry3 and carry2 of the physical target
   stages. Each equality uses its original sharing depth and incoming carry.
3. Given D with Covers D, apply logLocations at the initial signer state.
   Both cover predicates quantify over hashInput of every machine state.
   The common region of LogRows and LogCapTail is the union of KeyWord
   and unclassified non-message coordinates. The regions at indices 3, 2
   and 1 coincide by evaluation of their addresses, including the non-key
   restriction in both. Thus third, second and first give the required three
   inclusions in the same nested unions. The earlier TargetStages.replay
   alone would use different regions. The promotion in logLocations is
   essential to place classified key queries in the common region.

Use installedActualCover from [FullPass](SignLogA5FullPass2752.md) at the
same sk and m. For each mark, a producer on all covering D gives
HasCappedRows by enlarging the requested finite table once, retaining its
inclusion and supplying the witness on that enlargement. Apply cap_tail_lt
to these three inputs. This gives the strict joint tail bound
(58 / 10000) / 2^395 conditional on the producer. The same stage and cover
inputs work for an existing HasCappedRows producer with its own enlargement.
