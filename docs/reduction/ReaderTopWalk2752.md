# Keep the selected pair through the top walk

W21.164 at 86c6072ff, ReaderUpperAcross2752 §6 and NonceTopAudit2752.
Extend Offer and Exit as TreeOffer and TreeExit with a field
trees : ∀ a, o = some a → atPair t a. The walk target is

~~~lean
theorem walkTrees (code : HT3.Matched.Blocks im b) (rc : TopCall.Code im b)
    (start : Start b E T s) :
    SimRun im s (fullPass T) walkBudget (fun t o _ => TreeExit E t o)
~~~

In State.offerTrees follow State.offer. For a miss the new implication
has impossible antecedent. For a hit rewrite first_head. At i,j use
the two index bounds to remove getD on the use lists and apply Kid.idx
to the selected entries. Use atPickH with store_final and links at
fuel 9 for both slots, then transport along kept.mem. For the registers
use pair.left and pair.right composed with layout.left and layout.right.
In TreeOffer.finish apply atPair.move with out.mem and out.regs.
The original Exit proof gives all other fields. Retain TreeExit in
root_exit and recovery. In walkTrees use first_trees. The picked
branch provides access and both trees from TreeExtra, and the retry
branch retains the original HalfIndexed for retry_start. Both branches
preserve the previous budgets.
