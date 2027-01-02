# Pending children and the walk balance

RS-23 screens a shared invariant for the child insertion, lower
meter and owner walk. The pending list is the physical spine of
suspended suppliers. Use it for the common frame arithmetic and
charge each actual transition once. The row labels, layouts and
physical bank witnesses still come from their existing suppliers.

## The pending spine

A list entry is the pair `(parent, halfStep)` of a suspended
frame, newest first. The active index is 1 for an empty spine.
Pushing `(r,k)` makes the active index `2*r+k%2` and requires
that the parent is waiting at half-step `k`. In Lean the
independent combinatorial predicate can have this form.

```lean
inductive PendingSpine (wait : Nat → Nat → Prop) :
    Nat → List (Nat × Nat) → Prop
  | root : PendingSpine wait 1 []
  | push {r k : Nat} {todo : List (Nat × Nat)} :
      PendingSpine wait r todo → wait r k →
      PendingSpine wait (2 * r + k % 2) ((r, k) :: todo)
```

The two machine-specific `Stack` predicates correspond to
`∃ todo, todo.length = d ∧ PendingSpine (Waiting ...) i todo`.
Induction in either direction uses the existing root and push
constructors. An induction also maps the spine between interpretations
of `wait` given the pointwise implication on the entries of `todo`.
Only the head requires its particular `Waiting` transport. Retained
owners use the old memory and length facts for the tail.

For a path of length `d`, the interval containing its active
index is `2^d ≤ i < 2^(d+1)`. At a push, twice the lower
endpoint still lies below the new index. The parent integer lies
at least one below the old upper endpoint, and the parity is at
most one, so the new index is at least one below twice that upper
endpoint. The empty case is `1 ∈ [1,2)`. Thus `i.log2 = d`,
and every pending parent has smaller index than the active frame.
At a pop the parent is recovered by integer division by two.
These are stronger shared arithmetic facts than the two independent
depth bounds currently used by the stacks.

For the owner internal phases put `H = h.value.toNat` and
`m = remaining h i`. The old `64*(H-m)` term is exactly
`64*d` when `d ≤ H`, which follows on the live frame domain.
The owner root phases have an independent `64*H` allowance.
The lower meter already writes the pending term as `64*d`
and uses its own phase constants. The change of interpretation
does not create an additional balance on suspended children.

## One local ledger

At frame `r`, use the current half-step `k`, a publication
bit `e ∈ {0,1}`, and a partner offset `u`. The common equations
are

```
supplier(r,k) = 2r + k mod 2
partner(r,k)  = 2r + (1 - k mod 2)
width(k)      = floor((k+1)/2)
used[supplier] = floor(k/2) + e
used[partner]  = width(k)
tested         = floor(k/2) * width(k) + u.
```

Keep these equations at the existing `Lengths`, `Idle` and
`Scanning` boundaries. Parent waiting has `e = 0`, `u = 0`.
An arrival consumes its pending edge and publishes one child
at the current supplier. Counts become those for `e = 1`
with the same `k,u`; the partner count and tested cursor are
unchanged. A scan segment, including a range bypass, advances
`u` by the number of newly tested partners and leaves both
counts fixed. Its new tested total is the old total plus that
number. Exhaustion may normalize `(k,1,width(k))` to
`(k+1,0,0)`. Both counts agree after swapping supplier and
partner. The tested identity is
`floor(k/2)*width(k) + width(k) = floor((k+1)/2)*width(k+1)`,
where `width(k+1)=floor(k/2)+1`.

A skip that runs no child and no partner test, such as the cached
outer scan skip, preserves this local ledger. Only the edge's
actual outer cost belongs in the global budget. An early return
before all partners are tested retains the scan cursor or exits.
For example, at `k=1,u=0` the tested total is 0, whereas
the normalized `k=2,u=0` total is 1. Normalizing that early
return would charge a nonexistent test. Also retain the distinct
admissibility of an offset-zero suspended scan in the two existing
`Rest` predicates.

The physical bank update is selected by its proof, not by the
numerical count alone. Arrival moves the selected terminal and
appends one pointer at its bucket. Return transports the already
published bank and must not append a second time. A quiet skip
uses the existing field-preservation frame of that transition.
Keep the old `SlotBanks` pointer lists and separation witness.
In particular a high-half link write at a slot may preserve its
tag without preserving the whole 64-bit word at offset 24.

## Telescope after resource projection

Use the existing account formulas at the boundary. The lower
meter's `Pays` has the block and ordinary inequalities.
The owner `Spend` has separate pair, menu, offer and ordinary
inequalities. Each ticket must keep its original type. A scalar
total alone would identify one menu ticket with 49 pair tickets,
which is insufficient for the owner's continuation obligations.

For any resource coordinate with availability `A_i` at an
installed cut and ticket cost `c_i`, prove the local inequality
`c_i + A_(i+1) ≤ A_i` from its prior and successor invariants.
For positive transitions this also gives a strict decrease of
the existing aggregate fuel. Add all inequalities along the cut
list to obtain `sum c_i + A_final ≤ A_initial`. Exact equalities
telescope exactly. A terminal exit may discard residual availability
and only has to bound its actual final ticket. Cancel on addition
before using any truncated subtraction. For example, deriving a
delta from `cap - used` requires the successor bound `used' ≤ cap`
in that very coordinate. This condition is already carried by
the physical `Valid` or owner `OK` premise.

The first reusable piece is the common spine/length/cursor arithmetic.
Replacing the state-specific proofs would require showing their
exclusive retention goes down. The pinned R4 stage contains 157
`SignLogCapChild*` modules (535,767 bytes), 120
`SignLogCapLower*` modules (340,903 bytes), and 68
`SignLogCapWalk*` modules (317,652 bytes). Those are retained
family totals, not estimates of the duplicated arithmetic or
of S2 savings. The frame can reuse the exact paid traces already
exposed by RL-08 without weakening their physical endpoints.
