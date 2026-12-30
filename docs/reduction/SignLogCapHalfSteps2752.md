# Advancing only at real half-steps

Count successful draws by the smaller of the scheduled half-step and
the first exhaustion index. Before exhaustion this counter increments
by one. At exhaustion and thereafter it stays fixed, and both scheduled
branches read an empty option. There is no physical arrival obligation
for those branches.

A real left draw sees the first j right entries. A real right draw sees
the first j+1 left entries. The stopped lists identify these groups with
the exact untruncated child prefixes. Their sweeps therefore give a
dispatch for the stopped root and a run in the order supplier's order.
