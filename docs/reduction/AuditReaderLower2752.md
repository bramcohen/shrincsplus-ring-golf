# Audit of NonceLowerCallback2752

Reviewed W22 at 470697a8f5bcde257f06193e9b519baed9af7667. The
lower comparison passes on paper subject to the stated common
heap, public replay and input hypotheses. Receipt identification
remains separate.

1. SignAttachedResult gives call addresses 0x1c84, 0x1e0c,
   0x1f70. The respective results have offset 4. In
   SignLogPathWindow the three body intervals start 20 bytes
   past those results. In SignLogReveal the two close upper
   ends are 0x1d68 + 168 = 0x1e10 and 0x1f0c + 104 = 0x1f74,
   both excluded. The window at 0x151c and the remaining reveal
   intervals avoid all three. Thus no accidental equality at an
   interval end. The two intermediate states in selected_both
   have offsets 8 and 16. At three steps pathPC has offset 24.
   At a zero-step tail of before_reveal the stop test is already
   true by successPC. In the step case its impossible reveal
   arm uses only the remaining Steps run, so adding the universal
   fuel statement to the induction does not assume uniqueness.
   The strict-length contradiction compares first components at
   the same total fuel, even though resultPC is transient.
2. The starting state in R9aPaymentBank.Search.path is s,
   the entry state. Use no entry.pre when comparing to the
   independently constructed run from s. For the given result
   take the pairs from Search.selected one and use report.selected
   one for the cursor, exactly the two uses distinguished in
   R9aPaymentHandoff.Search.pass. Together quantifies over all
   AtSeek, Caller and Side witnesses so its second invocation
   may use the physical seek directly. Retain Won on the same
   state after replay. Its fields pc, one, base, links, view and
   digits are hash independent. This does not require replay of
   the archive or a bound on the replay's residual fuel.
3. SignLogHeapOppTip.opp constructs tv and tx on one pairsOf
   family before proving the weaker label conclusion. Use these
   local witnesses, since the final label conclusion alone loses
   the needed slot identity. At each depth the pair is forced by
   the two register equations or the preceding chosen parent's
   children in the same state. SignLogHeapLinks.pairs_slots
   returns a slot for each component with a possibly different
   index. Choose that index separately per component and keep it
   through view_words, words_eq and the reverse view_words.
   This gives the three words even at depth zero. For q < count,
   count−(q+1)+1 = count−q lies in [1,count], leaving depth
   zero exclusively for the bottom label and nonce.
