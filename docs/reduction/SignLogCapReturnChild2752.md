# Return of the newly appended child

The accepted append lands at the increment of the child end pointer.
The code adds 32 to the current record pointer, stores its low 32 bits
at offset four of the child frame, and branches on the pass register.
In the first pass the branch lands at word 18 of the seek.

The prefix takes exactly three instructions after the indexed helper.
With the call and helper the bound is 2571. No further scan or output
operation is needed before the parent reload. The check reconstructs
the signed branch displacement from each installed word.
