# Cache evidence in the paired owner loop

Strengthen Live.Origins to take x : Paid and the current live set L.
Alongside its ledger retain

    ∃ a, Cache.History x.h x.p a L s ∧
      ∃ d w y u z b, Front x d w y u z a b.

The witness a is fixed by startBoth. The stored Front yields the actual
initial left labels, and the History retains the information needed to
read them at s. It is unnecessary to identify a uniquely. Every step
preserves the witness of the preceding step.

Give OwnerBorn two more parameters, the current live set and current
state. Its tip branch retains Cache.RootAt with the original entry,
original written state and current state. The ledger still quantifies
over the written state and retains the chain of RowCopy facts from
that state to the current one. When L grows to M and the active slot
words are unchanged, map the predicate of the ledger using RootAt.move
at each tip and identity at each internal record. This map does not
alter the count vector, historical states or Retains proof.

At start use History.empty. For an ordinary step use History.move with
KeptCopy and Cache.Keep.body. The existing Unchanged hypothesis supplies
the entire cache region. Off-cursor steps and callback reloads use
copyOff and copyAnswer. At the offer the PC/register update has identical
memory. For the deep merge use WriteAt.copy and WriteAt.cache. The
indexed merge first updates the pending slot, then stores its link.
Move History and RootAt twice using Pending.copy and Pending.cache then
Linked.copy and the unchanged region below 0x100000. Use the existing
composed record frame for inserting the inner birth.

At a tip use the same witnesses from Append.runBorn for both sides.
Birth.advance handles the new History, Birth.keep transports every
previous root through the enlarged set, and Birth.root supplies the
new one. Apply Ledger.insert after this change of predicate. In
Origins.tipRead open the single RootAt.history witness for Back, Done,
Result and RootQuery. This ties the hash reply used for the saved value
to the request on the current cache. Independent existentials for two
different setup states would be insufficient. Carry Origins through
the root bucket traversal to OwnerView with exactly the same live set
as its Lane. The cache construction and the deduction of Rows from
these inputs are separate lemmas.
