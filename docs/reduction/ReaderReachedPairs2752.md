# Recover four operand pairs on matched physical choices

W21.138 specializes NonceOwnerBank2752 and the root case of
NonceLowerCallback2752 at 16da4d978. For l and r at the same issued
ticket and reached as in ReachedCells use the following implication.

~~~lean
theorem Receipt.MatchedChoices.pairs (c : l.MatchedChoices r) :
    ∀ i, l.r.pair i = r.r.pair i
~~~

* At 0 the state is v. The common digest fixes Paid.rowIndex via
  the place and profile and fixes the address words via drawAddress.
  NonceOwnerBank compares the two actual query packets, possibly
  through a third common payment. Project unpackWord at positions
  2, 3, 4, 5 by query_word on the two owner packets. These are the
  two words at x17 and the two at x18. Append 3 to 2 and 5 to 4
  in that order. Conversely with Shared.accepted and those pairs,
  CallbackAddress.owner gives identical queries. A Roots witness
  with Held and the front also gives this equation to the particular
  model callback by Roots.agree. The owner comparison needs a
  shared model or the corresponding actual selected word equations.
* At 1, 2, 3 use the first states of ht0, ht1, ht2 respectively.
  The ticket fixes the address via accepted and the place. The
  selected path depends on the incoming target too. In execution
  order the needed inputs are zero at ht2, then result ht2 and
  result ht1 targets. For each k assume Won at the two actual
  first states for a single final heap G, allowing distinct builder
  inputs. This is the physical comparison of NonceLowerCallback.
  Unpack the two views. RootHit.same equates the two root operand
  registers. RootHit.root_slots gives Slot at the left x17 and x18.
  For each slot compose view_words, words_eq and reversed view_words
  at displacements 0 and 8. Substitute the register equations of
  both views before appending the two words. This suffices without
  comparing any trail below the root.

Thus a query on the owner side and three common heaps suffice for
the four pairs. No salt equality is needed for this implication.
Ticket addresses alone do not entail equal operands. For example,
in an owner packet leave 4328 and 4320 unchanged, fix x17 at
0x104000 and x18 at 0x104020, and change only the word at 0x104000
from zero to one. The first two packet words agree while the first
pair component differs. This is an example about address words,
not a pair of reached executions. The physical match still needs
the owner and search replay arguments.

Use MatchedChoices in place of pairs in SelectedCells and retain the
same Reached quantifiers to derive the comparison without assuming
that matching physical choices occur at any other trial.
