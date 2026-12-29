# Physical root checkpoints

Before each live half-step the machine is at seek with a clear cursor
and the index of that draw. Use a prefix from the previous observable
state to this checkpoint, retaining the refusal counter and slot count.
The available traversal budget pays that prefix and leaves a local
reserve. The heap assertion may depend on the draw index and reserve.

A child arrival supplies the prefix to a child return, the opposite
bank's selected group, intact owner control, and the two entry trees
needed for each pair. Its final condition concerns only the state after
a boundary with fixed inputs. The sweep proves that condition applies
on every actual resumption path. The next checkpoint follows from the
boundary itself, including the increment and cleared cursor.

The greatest live index is 24499. The largest non-callback charge after
one child arrival is 9761. The arithmetic check also shows the part of
the 700 million traversal allowance left if every draw used that bound.
It does not claim a bound on child generation.
