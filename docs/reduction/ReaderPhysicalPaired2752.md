# Preserve the second return in paired owner search

The two search witnesses in pairBudgetFor already supply the
physical prefix and the permitted model prefix. A unary success
postcondition forgets which callback produced the model return.
Strengthen the postcondition to P i j for those same final states.
The public pairBudget uses the predicate fun i _ => Typed i, so
its success and retry cases stay definitionally unchanged. Each
prepend rule copies the postcondition on the same two terminal
states. A retry uses no successful postcondition at all.

At a successful callback the existing select continuation has
both Done witnesses and both x10 successes. Pass both through
OnHit. At this exact scan use Evidence.reach, Sound.off and
Book.same to keep the paired Book at the two arranged offer
states s and t, as in Evidence.view. Keep the left OwnerView,
Held, Roots, the left menu reads, and both answers.

```lean
def SuccessAt (x : Paid) (a b i j : MachineState) : Prop :=
  Issue.Opening.Typed i ∧ PairedHit x a b i j
```

Projecting the left fields recovers Live.Hit. Conversely a
separately witnessed Hit and typed model return do not give the
paired Book, so preservation during induction is needed.

In ReturnedOffer.reachedHit concatenate Front.jump, the permitted
run to the first model seek, and the right prefix. This gives
good x.h ownerStop (.leaf x.p) (model x y) j n, including its
actual query trace and permission for every request. Keep this
prefix and Typed j with the exact right Done in CallbackAt. The
target y is the value in the original ring cut. The retry case
still contradicts the issued left endpoint by sameOwnerEnd.

## Reading the two views

Both cache flag tests are exactly membership in the same Book
set. For each installed half use Payload.children to equate the
child addresses. At each occupied heap record, use the two
Cell.child equations for offsets 16 and 20. Alignment converts
each getWord32 to TopSeek.word as in At.pair. The two words are
definitionally the two components of Lower.children. Thus every
chosen record in the left OwnerView has equal children in the
right arrangement. Roots supplies equality of x17 and x18.
Use the decreasing path induction of ReaderPhysicalReturn2752 to
identify ownerHalf for every owner. Done.frame and Done.snapshot
on the right preserve these observations through the model
return. Only hot children need agree.

Consequently the controls of a reading can be recovered from a
typed model return and its permitted trace. Two such returns
with equal model starts and matching common requests synchronize
by typedOnCommon. This result leaves comparison across different
initial models and the prescription of common replies open.
