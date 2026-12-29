# HT3 list addresses at the first seek

The writer reserves two 32-byte regions and two four-byte regions
per slot. Thus the next list starts 72 times the capacity beyond the
current start. Only the first 32 times the capacity is used for input
records. The starts remain divisible by eight. A stronger claim of
32-byte alignment fails, for example at frame 512.

Summing the scheduled capacities gives the bound 0x4d7210 on the end
of every allocation. A monotonicity argument suffices for the separation
of arbitrary frames. The script checks this bound, checks the two starts
observed during the first tip insertion, and counts each residue modulo
32. In Lean the capacity is taken directly from the frame writer.
