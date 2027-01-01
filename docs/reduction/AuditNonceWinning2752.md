# Audit of the unrestricted winning verifier

Conditional pass for won_grid in NonceWinning2752 at
`fd85bafa84398952e1d74a1cd3b63121ec4a300a`. Agreement of the
actual histories is essential. This audit does not establish the
population hypotheses, alarm or physical writer.

## Checks

SignerLog.sub_eq in SignLogImage2752 is reflexive. With the
coverage and no-failure fields, honest_outputs at zero gives a
successful key result. Rewriting key determines its value. The
keygen and signing floors used by counted are respectively
380724 and 3217187. PaidIssues asks for 3115008 + 1, covered
by the latter. Dropping the nonnegative issue term leaves the
exact Q − 6 room needed by walk_done. There is no extra four-read
prefix in this application. At a sign, eval_on_calls uses
calls_subset_footprint on the signScope summand before choosing
the common continuation. This compares the response without
claiming equality of arbitrary call counts.

The two inclusions for won_compile have opposite directions.
Preserves.reverse reverses only the target. Every issue in the
Run history must be in the original list, while every original
read with answer H q must appear in the Run history. Neither
inclusion requires the other direction on reads.

## Shorter proof at the padded tree

Keep the proposed Boolean and event equality induction, applying
it just once to w.tree with sub. Transfer the padded win and the
event length bound from counted to H. Use walk_done directly
at H and project agree to get

    (events programs w.sk H w.tree).reverse =
      (Run w.p w.tree w.x w.N).1.2.

Use trace at H to transfer the padded win to w.raw. For the
remaining list comparison use the following projection of
ReaderWinningPad2752.padded under its ambient variables.

~~~lean
theorem pad_preserves (j : Query) (t : Raw size Bool) :
    Preserves (events pg sk h t) (events pg sk h (pad j B t))
~~~

Induct on t. Use Preserves.refl at done. At ask use the induction
hypothesis at h q and Preserves.cons on the head read. At sign
let v be the evaluation of the sign program at h. Apply the
hypothesis at v and cons the issue. Compose by Preserves.trans
with the first projection of extra_reads on the sign node whose
continuations are padded. This includes zero padding. No payment
hypothesis enters this projection. Apply it at H to w.raw,
reverse the target and rewrite with the displayed equality.
Use the two inclusions above in won_compile. This eliminates
rawScope monotonicity under pad, scopeWalk and the separate
PaidIssues derivation. The restricted signing floor is still
needed for counted.

## Ordered reads

ReaderWinningLog2752.hash_events and finish_events already give
the exact map equality proposed for read_of_list. To retain the
suffix for the same witness, strengthen won_player before
existentially hiding the forgery. At pure none a win is impossible.
At pure some use finish_events with empty prefix. A coin leaves
the prefix unchanged. At a hash or sign cons the corresponding
event onto the recursive prefix. Expansion distributes over
append by induction on the prefix using append associativity in
the issue case, and fixes a read-only suffix by induction on
that suffix. Thus in the reversed history this block is the
reversed initial segment. Won alone records no such ordering.
