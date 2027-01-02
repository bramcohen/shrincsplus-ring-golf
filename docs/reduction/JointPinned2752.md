# One conditional comparison for all accepted terminal columns

Fix a trace u, an initial set I of the prescribed size and offsets o.
Write n for the final center count, h for the length of o. For each
column tag t and injective roster f, forcedDraw substitutes the tag
columns of the target, final centers and guard helpers, then evaluates
fixedDraw. Define pinnedTotal to sum startMean of those forced draws
over all t with accepts o t = 1 and all f.

    pinnedBound (S : Source k q) (c : Case) (u : Trace11)
        (I : Finset (Fin q)) (size : I.card = u.1.2.2.1.val)
        (o : Offsets) (g : ℕ → ℚ) (P : ℚ) :
      normalized k (pairDraw S.family c u (I,o)) ≤ allowance k q u g o * P ↔
      pinnedTotal S c u I o ≤ (orderedCount (finalState u).2.2.1.val o.2 : ℚ) *
        (g (finalState u).2.1.val / 2048)^o.1.val * P

Proof. Replacing columns preserves the owner coordinate of draw, hence
all centers at date zero. Every nonzero fixed draw has a contributing
description, whose pair field and support_fields imply that the actual
center set is I. This proves the hypothesis of startsExact after the
substitution, including for draws that changed their later event status.

Use columnSplit and linearity of normalized. Rejected columns vanish by
rejectedColumn. Apply fixedSplit and fixedAverage to each remaining tag,
then startsExact to each roster. Collect the common positive multiplier

    (U-1)^(q-|I|) · 2^200 / (1020^(1+n+h) · h!).

Expanding guardCost gives the same multiplier on the right times
orderedCount · (g/2048)^h · P. Cancel only that positive multiplier.
There is no division by orderedCount, by a rate or by a row price.
The result includes h = 0 and empty accepted sets. Apply to each viable
representative in viable_iff to get pinnedTests_iff, equivalent to
ScalarQuote. Separate bounds per tag would be sufficient. This identity
keeps the exact pooled inequality and leaves the conditional turn and
rank estimates open.
