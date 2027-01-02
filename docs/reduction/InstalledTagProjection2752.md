# RL-32. One projected desk per visible tag

Use the section parameters and notation of Uniform2752NonceTagSource.

```lean
theorem installed_tag_projection (aligned : MemberAlignment Q xs tags) (obs : ObservedRow d Q xs)
    (active : Nonempty I)
    (agree : ∀ i, (paidCopy d hb Q (xs i)).Matches (tagLeaf tags desks (xs i).tag).desk)
    (ok : ReaderLeaf.rowTest programs a (Q-2) (tagLeaf tags desks) (fun i => (xs i).tag) (fun i => (xs i).game)
      (paidAtom Q xs pre) need r cost) :
    ∃ (s : VisibleSource B) (V : TagLeafProjection B), s.leaf = tagLeaf tags desks ∧ s.row = r ∧
      (∃ i, eligible F T a D R (xs i).member.val) ∧
      VisibleOpening d hb Q xs s.leaf ∧
        (∀ b, V.carry b = (s.leaf b).carry ∧ V.coins b = (s.leaf b).coins ∧
      V.pk b = (s.leaf b).pk ∧ (V.desk b).back = (s.leaf b).desk.back ∧
      (V.desk b).selector = (s.leaf b).desk.selector ∧
      (∀ es m o, (V.desk b).payload es m o = (s.leaf b).desk.payload es m o) ∧
      (∀ es q, (V.desk b).partialWord es q = (s.leaf b).desk.partialWord es q)) ∧
      (∀ k, ReaderLeaf.Visible.feasible s.row s.required k (actualBids V k) ∧
        ReaderLeaf.Visible.balanced s.row k (actualBids V k) ∧
        ReaderLeaf.Visible.markedAt s.required k (actualBids V k)) ∧
        (∀ b, Priced (V.desk b).quote) ∧
        ∀ i, let c := paidCopy d hb Q (xs i)
             let p := V.desk c.tag
             let s := (V.leaf c.tag).paidTag programs a (Q-2)
             let u := paidAtom Q xs pre i
             let g := (xs i).game
             c.Matches p ∧
              (∀ j ≤ Q - 6, Run (c.target p) c.tree Desk.labels j = c.path j) ∧
              cost i ≤ s.rateSum g u ∧ (need i → s.marked g u) ∧
              castQ (4*floorQ + (cost i + ind (need i))) ≤ castQ (4*floorQ) + s.bill g u
```

Apply installed_tag_source once. Keep the resulting source s and the
eligible index, so the conclusion has an actual paid population. Instantiate
interpret d hb Q xs with VisibleRequirements.mk at Source = VisibleSource B.
Its eleven projections reduce to the fields and tests of that same source.
Thus the five premises of installed_source_and_projection are exactly
opening, the two existence statements for payload and word, bid existence,
balance and marks obtained above.

Take the resulting V. For each b the first seven components give equality
of the fields consumed by the run. The last component, at every es and q,
proves feasibility, balance and marks for the bid V actually chose. Apply
it at the three projections of k. The first conjunct is the remaining
input to the universal projection implication in installed_tag_source.
It yields pricing and all path, rate, mark and bill claims on V itself.
No uniqueness of feasible bids or equality to an independently chosen bid
is used. The conclusion keeps balance and marks for the chosen bids.

For matched copies instantiate xs with matchedCopies and d with the
winnerOrdered posterior data of matched_tag_opening. Use matched_alignment
with the tag decoder and matched_observed with the same winner data. This
removes alignment and observation from the hypotheses. Nonemptiness,
copy agreement, the row test and the matching and decoder inputs remain.
