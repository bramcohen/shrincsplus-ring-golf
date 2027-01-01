# Realize both top tree selectors in the original memory

W21.162 transcribes ReaderUpperAcross2752 §6 at 6abafc73e, audited in
NonceTopAudit2752, on 3710e4afb. Use atTree, atPair, atPick and atPickH
as stated there. The memory transport needed for the two selectors is

~~~lean
theorem atPair.move {s t : MachineState} {a : Tree × Tree}
    (h : atPair s a) (mem : ∀ p, t.getMem p = s.getMem p)
    (left : t.getReg .x17 = s.getReg .x17)
    (right : t.getReg .x18 = s.getReg .x18) : atPair t a
~~~

At each node the memory equality identifies the first two words and
the word at offset 16. Thus both children in the recursive predicates
start at exactly the old pointers. Induct on the tree before rewriting
the two root registers.

For atPick induct on shape. Use Rep to reject mismatched states.
At a join Indexed gives PairOk, whose first and second projections
bound the two reads. Use Wf for both child top indices. For atPickH
induct on fuel with room as in §6. In the successor join branch
rewrite pow_succ and reassociate to get room at 2*j, then add
2^f for the right child. Links replaces PairOk. In each selector
rewrite getD with the proved index bound, apply slots and recover
the two pointers by the zero extension calculation in link_word.
At tips slot.left gives exactly the selected entry number.
