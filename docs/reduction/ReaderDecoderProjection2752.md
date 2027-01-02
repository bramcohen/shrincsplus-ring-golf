# Installed Reader decoder agrees with the signer pick

This is the pointwise step of R.12.2 from ReaderDecoderPlaces2752
(PR #678, dd8a817c29cfacdaf213b916964e5a271bf5117e).
It compares two computations on the same supplied message word.

## Exact statements

Use the installed point, the carry `pairCarry` given by
`fun p _ _ _ _ => ⟨Top.markFor pair p.2.2.2.val, Top.token_lt _⟩`,
and `mark := Signer.TopTokens.mark`.

    layout_token (a : BitVec 256) (h : Uniform2752.Digest.good a) :
      (DigestP.layout point2752 ⟨a.toFin,h⟩).2.2.2.2.1 =
        (Uniform2752.Digest.layout ⟨a,h⟩).2

    check_pick (m : Census.Mask (Fin 512)) (pair : Node × Node) (a : BitVec 256) :
      Draw2754P.check point2752 m (pairCarry pair) a.toFin = true ↔
        ∃ p, Uniform2752.Digest.pick (mark pair) a = some p ∧ p ∈ m.allowed

    decoder_pick (f : Failures) (z : usable f) (pair : Node × Node) (a : BitVec 256) :
      decoderP point2752 (quietScan (pairCarry pair)) f a =
        (Uniform2752.Digest.pick (mark pair) a).bind
          (fun p => if Payment.held (BankHistory.acceptedAt f) p
                    then some a.toFin else none)

## Proof

The point definitions reduce to the same two numerical fields with
proof-irrelevant witnesses. Both good-word predicates use the same
limbs, quotient bounds and limit, since 29 × 197 = 5713. On a good
word, Payment.layout_eq identifies the two places.

For the token, write x for the limbs and q for
`x.2.1.val / base * 33546 + x.2.2.2.val / p`. The ordinary digest's
parse is the old accepted parser followed by a restriction, and that
restriction keeps q as the value of the combined field. The P parser
makes q that field directly. Both take the first projection of
`takeLow 75723 5713`, whose value is q modulo 75723. The ordinary
layout's arrange and packet, and the P layout's permute and order,
only move this token. Compare the two Fin values by Fin.ext. The
P layout's rectangle output can be destructured as a sigma over a
coordinate pair to expose the unchanged auxiliary fields.

If the word is not good then check is false and pick returns none.
If it is good, unfold both gates. Rewrite the place and token by
the two projection equalities. The carry ignores the label, route,
ranks and j, and is exactly the ordinary packet mark at that place.
If the mark differs both gates reject. If the mark agrees, pick
returns the common place and check is precisely its allowed test.

For the decoder prove its underlying Boolean test is true iff
there is a pick in acceptedAt f. In the strong branch the four
postedMasked fields reduce to the four failure fields, so the
check_pick result is membership in acceptedAt f. In the other
usable branch, Search.anyPlace makes the bare mask test vacuous.
The wide membership test is in (Wide.data z).s, definitionally the
same keep set. For a successful pick, Payment.read_pick identifies
the place tested by the wide membership with the picked place.
If pick is none, check_pick precludes a true bare check.

Finally split on pick. In the none case screening returns none.
In the some case the underlying test is true exactly when acceptedAt
holds at that place, since some is injective. That proposition
decides both the screened result and the held filter. numberOf
supplies the same a.toFin in both outputs.

The identity is for any usable f. Comparing acceptedAt f with the
actual reached winning and earlier trials is a separate premise for
issued evidence.
