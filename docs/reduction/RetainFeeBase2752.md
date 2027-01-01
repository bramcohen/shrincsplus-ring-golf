# Base of the fee recurrence at 2,752

The base function for active count j and index i reads the signed
difference table of the existing 78-step ledger. Keep the ledger as
a parameter. At j below six, take the j-th row, lift to integers and
apply i iterations of the rule

    next[t] = current[t+1] - 256 current[t].

Missing entries are zero. Return the nonnegative part of the first
entry only after the last iteration. In particular the intermediate
values must be signed. At j at least six, return the common denominator
at index zero and zero elsewhere.

Only the first six ledger rows can affect the result. Truncating the
ledger to six rows is therefore exact. Induction on the row index
identifies lookup on the truncated list, induction on the input list
identifies each difference, and induction on i identifies the full
iteration. This removes the dependency of the evaluator on the ledger
proof without duplicating the ledger data.
