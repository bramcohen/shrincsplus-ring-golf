# Binding by one-sided recovery of quotients

This specializes NonceIssue2752 at 19424381b. It avoids reconstructing
a second passing verifier run from issued bytes. Use ReaderOperandBounds,
ReaderWriterFields, ReaderLaunchWitness §2 and ReaderPath §2 at 16bdc0301.
The premises here are physical recovery on the actual reads and the
matching of the issued catalog in ReaderLookupSupport §§10–11 at
47df30acd. Only the issued ticket case is needed.

## Quotients

Use the opens and namespace of ReaderOperandBounds2752. Put w equal
to the verifier fields and v equal to the issued wire at the same
profile. The three fields of Common can be replaced by the following
one-sided interface.

~~~lean
structure IssuedOperands (w v : Wire.Sig2752 k) : Prop where
  path : ∀ i, ∃ u n,
    Sibling.Good (Wire.pathMod k i) (w.path i).val u ∧
    (opposite w i u).toNat = n ∧
    (v.path i).val = pathQuotient (Wire.pathMod k i) n
  leaf : ∀ l, ∃ b x n, screen w l b = some x ∧
    (BitVec.ofNat 128 (LayerFields.combined w l x)).toNat = n ∧
    (v.leaf l).val = n / newCT l.val
  top : ∃ m x pk n,
    Last.candidate w.top m x pk < 131 * 2^120 ∧
    (BitVec.ofNat 128 (Last.candidate w.top m x pk)).toNat = n ∧
    v.top.val = n / 2^19 / (5 * 75723)
~~~

For each path i take the witnesses, rewrite the left side of
(w.path i).val = (v.path i).val backwards by path_value i u good,
then substitute n. For each leaf do the same with leaf_value at
the screen equation. At top rewrite backwards by top_value on
the displayed bound, substitute n and apply Nat.div_div_eq_div_mul.
Only the identity (a / 5) / 75723 = a / (5 * 75723) is used.

Use these three conclusions directly in the last three positions
of Fields. In writer_of_issued change the last conjunct of bind
to a pair of IssuedOperands and the other six fields of Literals,
dropping opposite. Use exactly the applications to Ends from
Literals.fields and the salt argument of NonceIssue. This change
is local to the proof of SameOpening.

## Supplying the equations

At the matching issuedKey, the framed message word and salt fix
the profile by the digest read. Use the wire of the actual
retained receipt, transporting along this profile equality.
Its payload equation follows from Receipt.At.bytes and the
retained packing equation. For the opposite values use the
following projections of the physical descent.

* At top take n to be the natural value of the opposite 128-bit
  root across the ordered final pair. The passing candidate bound
  comes from its checked construction. The recovered ordered
  pair from the key links supplies equality at that side. The
  last equation is Retained.terminal with the receipt's front,
  launch, held and root words and e taken to be along at width 128.
* For each double tip take n to be labels of the selected path.
  The passing screen supplies b and x. The examined triple recovered
  in ReaderPath gives the opposite value at the ordered input
  of the join, hence the equality after conversion to a natural.
  KeptHead.quotient in SignLogRetainedHead gives the issued field.
  The same triple identifies its nonce, as used in KeptHead.tip.
  Repeat at the four wire indices. The screen carry on the
  issuing side need never be used to invert a second quotient.
* For each ordinary edge use the same ordered input recovery.
  Choose n at the selected ordinary sibling. The passing check
  supplies Good at its actual residue. For the writer equation
  use Offer.actual and tail_sources as in SignLogActualSiblings.
  Index the first ordinary edge by 35, decrement once per ordinary
  sibling, leaving the cursor unchanged on special edges. The
  segment partition in NonceHeadAssembly gives all 36 indices
  with exactly one source each.

For upper marks apply the screened cut recovery of ReaderPath
separately at each opened leaf. The submitted step counts have
the fixed digit sum. Once each is bounded in the same direction
by the corresponding opened count, strict inequality anywhere
would make the sum strict. Thus all cuts coincide. Use the
recovered literal at each cut, including the last operand
before hashing. Use the actual catalog entry for the same
ticket to read the issued cut. The starts in the mark array
are 46,67,89,110 with lengths 21,22,21,22. In the last segment
the final coordinate has index 131 and is lastTip, by
Retained.topLast at physical field 133. The other 85 coordinates
are marks in the interval [46,131).

## Lower literals

Choose Id as in ReaderLaunchWitness, recording the **full**
input at an endpoint and the selected rank in the two menu
rows. At the active row-one join keep the identified nonce
in the degree-seven assertion as well. This last fact is
available from the quarter-pair argument of PlayerDescent at
the actual pair query. If it is obtained only when descending
to the two children, apply that pair argument in the proof of
the ring implication to the supplied active endpoint. It gives
the nonce by pin_alias on the examined indices and the genuine
child zeros. The ordinary grant proof alone would not suffice.

At each mate the endpoint is the mark before its first unary
step, or the loaded zero when there are no steps. Project the
literal equality and the chosen rank from Id, then read the
same issued mark at the catalog cut. The zero mate at row
zero needs no membership. At row 45 the active endpoint has
degree 13 plus the final digit. Use the full guard equality,
including bit 128. At cut 34 the step at 33 recovers the wider
operand. At cut 35 the step at 34 recovers the low 128 seed
bits and forces the high submitted bit to zero, as in
PlayerDescent. This proves the required guard implication
without assuming the initial guard is a 128-bit field.

These implications require the uncharged first-read comparisons
of ReaderPath, including the full-width endpoint and the actual
ordered operands. No claim follows from equality of the two
final hash outputs in isolation.
