# Owner callback step at a paired offer

Use a call state s with OwnerPass.Ready l s and two reads

    (s.getMem 4328).toNat = p.1.val
    (s.getMem 4320).toNat = Packets.pos p

These follow on the physical side by Ring.fields and Decoded.first,
ringPosition, AtSeek.fields and OwnerInputs. On the model side they
follow from ComparedSearch.offer at the first seek and OwnerInputs.
Word zero of query s is the digit shifted twelve plus four. The shift
does not wrap. Word one is the position divided by 512, exactly
upperDigits p 0 since the low digit is below 512. Apply offer_permitted
at index zero. Inside enter transport the 2, 20 and 17 ordinary
instructions as before, using drySteps and the existing stopped
prefix. The ECALL at 0x2130 supplies the singleton by goodHash with
op.input, giving good on the same Answered in 40 instructions. The
after_hash segment and ordinary_return are dry at their own lengths.

Let offerFrame s t mean equality at every Away word except 0x2008.
For either side obtain at most 12265 instructions ending in one of

* status 4, stack 0x18d0 and Back l t 0, or
* status 0 or 1 and Done l s t (h (query s)).

Retain good and offerFrame in both cases. On four take restored's
13 instructions, the branch and the three instructions of miss_return
as in refused. Restored.mem and miss_return's memory identity compose
with Returned.frame. This gives the exact 17-instruction dry suffix.
For an ordinary status use Done.frame. In either case Away includes
all count words by CountCell.bounds, every bank word above or at
0x800000, OwnerInputs, and each retryExtra, counter, field, retry and
bitmap address. Thus it yields LowerFrame, countFrame and Kept.

At a pair of calls take equality of the query, target, pad, count,
and equivalence of Veto. The query follows from OfferCells and
OwnerCells, the other reads are direct. The two statuses agree by
unfolding drawn and status. Case split on the two callback results
and Done.exit, removing unequal statuses, contradictory count tests
and contradictory vetoes. Four, last and veto all give two Back zero
results, hence RetryCut.zero 49 with the row determined by l. Selection
gives both Done with x10 = 1, sufficient with the read facts for
Front.typed. Resume gives Done and Resume twice and the new counts
are old count minus one by debit. Only this case recurses.

For the one-step budget lemma reserve 12265 on each side. In the
zero arm allow four further steps, in selection 84845 further steps.
For resume invoke the residual pairBudget at the exact two reached
states with the two Done and Resume witnesses and prepend the current
paths. The caller may debit the actual lengths instead of 12265 by
giving the continuation those lengths. This matters for a traversal
charging the screen only on draws.
