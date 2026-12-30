# Carry into the actual owner row

The target in SignerLog.Scan.TargetStages.Carry is

    ownerReferenceBound (paths : LaunchSupply sk m)
      (top : evalWithAnswerFn h (Top.root Top.scanFull sk) = some pair)
      (reach : Reached 0 p (S sk m sa a) h) :
      ((S sk m sa a).r1 h p).2.2 < newCT 0.

This is about the reference hash h, before any row replacement. It
justifies the choice of the finite index c in OwnerAt independently
of the replacement v. The carry comes from the recorded answer function,
which need only be correct on the queries of the base run.

## Remove the restriction on the first coordinate

The canonical payment uses a = BitVec.ofNat 256 p.1.val. The only use
of p.1.val = 0 in the non-top restart is to identify the low nine bits
of its first word with p.1.val. Those bits equal
((p.1.val mod 2^256) mod 2^64) mod 512 = p.1.val by its Fin bound.
Stores.A5.synthetic already proves Decoded at that canonical state.
Factor canonical_saved and restart through Decoded so that previous
callers keep their statements. This avoids requiring an actual pick
at that synthetic digest.

At HT0 the two starts have places (0,p.2) and p, identical target
y = ((S sk m sa a).r2 h p).2.2, and the same launch state. Apply the
two restarts using synthetic for both. Both 0x18f0 words are the word
of y, even if y were large. The two Lead facts and this equality are
all that paired_out uses. In particular it already covers HT0 because
the tree index, digit, upper word and cursor agree in same_side.

## Apply to the recorded answers

Let H project h to the permitted branch p.2, F be the base HT0 run
from the evaluated launch with target y, and G the answers recorded
by F under H from the all-zero table. Reach.first says the base run
succeeded, by flag. By replay and self_cover the base run under G is
identical. Use paired_out under G. The case of a failed root contradicts
the success pc by base_zero. In the successful case won_bound at the
chosen state gives readTarget below Lower.divisor .ht0, definitionally
54398 = newCT 0. The selectLeaf evaluation reads that very word under
G, by unfolding segment and fromLeaf. This requires no agreement of
queries outside F, nor that the chosen run under H matches its run
under G.

The implementation shares the branch on success and the Record.run
calculation across the three layers. Only the HT2 starts need a zero
first coordinate, which holds for both the base and chosen places
at that layer.
