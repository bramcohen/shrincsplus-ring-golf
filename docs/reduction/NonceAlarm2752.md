# Terminal signal from the installed history

For 5.8.6.1.4 and 5.8.6.3.3. Use the opens in
ReaderReleaseTrace2752 and Uniform2754TransportBottomDriverObserve,
including Channel. The core lemma works for any sizes, independently
of the message or verifier. All Lean references use 16bdc0301.

~~~lean
theorem ending_history {sz : Sizes} {D : Type} (c : Channel sz D)
    (d : Dig) (r : Starts) (T : DigTab) (x : D → Label)
    (t : Raw sz Bool) (es : History sz) (rel : D → Bool)
    (n L : ℕ) (safe : t.Safe L) :
    c.ending d r T x t es rel n L (historyCore d r T es) =
      historyCore d r T
        (((advance x (c.responding frame T (opening d r T)))^[n]
          ((t,es),rel)).1.2)
~~~

## The terminal fold

Induct on n generalizing t, es, rel, L. Unfold ending and project.
At zero split the tree and at ask split frame, at sign split L.
Each erun returns its initial core by reduction. At successor rewrite
iterate_succ_apply, putting the first step inside. Denote the displayed
responding service by p. Use valid from ReaderReleaseTrace on es.

* At done, the service state is fixed since merge at each coordinate
  is OR with false. Use iterate_fixed and erun at done.
* At ask q k the merge is again identity. Write v for visible x rel
  and a for (cached q es).getD (p.answer es q v). The new state is
  ((k a, .read q a :: es), rel) as in observed. Use ask_project.
  If frame q is none, hashBranch gives other, erun consumes one
  step with core unchanged, and update is identity. The selected
  default is c.other es q v. Apply induction with safe a.
  If frame q is some (z,m), erun uses ehqLookup after etouch.
  By askHash_ok its answer is T (z,m), so the selected default
  is c.fiber es q v (T (z,m)) and the continuation again takes a.
  Its core is askHash by definition, just update at the new head.
  Apply induction with safe a. Even a cached framed query makes
  this transition, because hashBranch applies getD inside the
  digest callback.
* At sign m k, zero L contradicts safe. For L'+1, put y j equal
  to rel j OR c.grant es m j. Use sign_project. By askSign_ok
  the opening input of payload is opening d r T m. The answer a
  is exactly p.sign es m (visible x y). The new core is askSign,
  hence historyCore on .issue m a :: es. Apply induction at k a,
  the new history, y and L' with safe a. This includes none.

At empty history and all-false release the iterate equals machine.run
by the induction inside states_eq in RecoveredStates. Use this
equality at n itself, with no Fin n index restriction.

## Physical specialization

Use gameAt, the same b and logged PhysicalTag as in TagPanels2752
at 66f860d7e. Write g for this game and s for the tag's ServiceTag,
q = Q−2 and u = (r,T,tape) for the atom. Apply ending_history
with c = s.channels tape, s.policy.x, s.pg, n = q, L = 2^40
and s.safe _ (.inl rfl) as in ServiceTag.replay. The left side
is s.terminalCore g u by definition. On the right use
Specializes.synchronize from ReaderTicket at i = q−4, with
the same specialization as PhysicalTag.at_suffix. For 4 ≤ q
rewrite q as 4+(q−4) in the run length alone. The resulting
history is

    es.map (record (opening (config g) r T)) ++ pref back (enlarged size)

where es is the run of the suffix service at q−4. The comparison
of ReaderPricedReplay2752 §1 at the inclusive endpoint identifies
es with the installed reverse history. This is a premise on the
reached path, including the accepted mask of ReaderMaskPlan2752.
The fold of pref is emptyCore by padding_unframed four times.
Induct on es. A record read preserves q and its frame, while a
record issue preserves the message, the only argument of update
besides the core at an issue. Thus the fold is historyCore at es.
For q below four the installed history is empty and there are
only unframed padding reads in the full run, as seen by the four
cases q = 0,1,2,3 and unfolding reads. This proves the same equality.

For P = point2752, unfold gameAt and Slot.selected and split
strong. In the positive case Spec.game of FinalPStrong has
covered equal to Wide.Scan2754P.event P by reduction. In the
negative case game in FinalPSetOmit has exactly the same projection.
Thus Installed.covered is identity on both branches. Choose E to
be sourceMark of SuffixSource2752 at 6d7aa54ab with this same tag
and atom. Rewrite by the tag equation. Installed.alarm follows
by rewriting the terminal equality in the first disjunct of
ServiceTag.marked. The core used here retains its original otherBad
field. This proves the two projections given the common tag and
reached comparison. It places no assumption on whether the
verifier event actually holds.
