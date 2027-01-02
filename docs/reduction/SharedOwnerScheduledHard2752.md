# Transfer the priced Owner receipt to the canonical stage clock

Let a be the scheduled Owner entry, after all preceding HT passes,
and suppose the physical Paid, Launch and matched HT0 handoff
witnesses identify the ring with the actual machine state at a.
Use the same secret, message sample, hash, scan index, level,
entry, tree and mark throughout. The selected place fixes the
Owner width.

If the stage stop already holds at a, its next stop is a and
the stage cost is zero. Otherwise the actual computation is
open at a. Run `a5_owner_priced_cut` from that physical ring
state. Its timed tape reaches a typed Owner return or the concrete
next cut. At the same raw fuel, a closed execution satisfies the
closed stage stop. At an open execution the typed return
satisfies the final `sharedNext`, since its stage index is
exactly the stratum. The concrete cut satisfies `readyC` at the
incremented scan and level. Both yield a witness for the canonical
first stop.

First-stop minimality puts the actual stop no later than that
witness. Monotonicity of physical compression counts bounds the
cost through the first stop by the price of the supplied tape.
This argument does not need equality of the first stop with the
full tape endpoint. The only new premise is the reached ring
identification with its Paid and HT0 handoff witness.
