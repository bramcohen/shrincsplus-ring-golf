# Both directories after an append

For the drawn child the append lemma already returns the extended
labelled directory. For the other child the written slot is known to
hold zero before the store. It cannot coincide with a nonterminal
pointer of that child's chains. It suffices to check separation from
their terminals and from the two label words of every record.

The next store advances the end pointer in the child frame. Its aligned
address is below the bank cutoff, so all heads, labels and links in
both directories survive. The caller supplies the separation facts for
the lists and heads and the bound on each new record.
