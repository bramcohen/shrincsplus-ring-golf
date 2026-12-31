# Fixed owner inputs during one bucket scan

Each routed partner writes the cursor word at 0x101058. The callback
preserves the owner input cells, both menu levels, all list entries and
the high reveal bank. Reload writes no memory. Induction therefore compares
each scan to the first scan on the union of these regions. The same induction
uses the unchanged source address to identify the current entry and drops
one partner from the remaining list.

The interval check in the companion script excludes every callback scratch
region and the cursor. The Lean proof uses the callback frame directly.
