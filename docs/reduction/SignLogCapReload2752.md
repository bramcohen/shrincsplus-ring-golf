# Reloading a live cursor

On return from a first-pass callback the PC is at the root seek.
The root test jumps directly to the nine-instruction child lookup.
A nonzero saved cursor routes that lookup to the range calculation.
With pass register zero a further nine instructions bring the machine
to the scan call. Thus the reload costs nineteen instructions on every
height. The scan and offer routing cost up to nineteen more.

The three ranges used are words 0, 6 through 14, and 24 through 32.
The full-list branch at word 3 differs between heights but is outside
the executed ranges. The check compares the three ranges directly
in the installed signer and checks each call PC. The Lean proof runs
the ranges in a short slice, preserving the stop condition.
