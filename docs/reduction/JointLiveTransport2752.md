# Directional live budget (staging)

Fix a layout L and frame f with f.t = L.first, and an actual
descriptor x whose mask is physicalMask and whose date is
L.first.val. Use a certified vector v truncated at m. Work at
one destination y with its own date s, guard bit z and price
block b. Put F = (flag x b).val. Assume the ordinary slots
A ∪ R are unresolved. For each lag in lags z assume t < m
and an injection representing the donor sites by ports with
donor at most vector (v.getD t.val zero10) K.alpha on that port.

The transport term in live_budget is bounded by the fast table
on incoming (v.take m) s b F z. As in physical_bill obtain the
row lengths by incoming_size. For Ready use realization of y,
its guard endpoint condition and no_early_marker from the same
certificate. Each t in the erased set differs from the first
by Fin.ext, so donorFlag gives t.val < 36 and enabled b F t.val.
Thus active_lag reads exactly the stated vector and donor0
supplies the lower price bound. Apply fast_transport.

Apply live_budget to the resulting inequality at that very
truncation. The window quote and exit allowance are split only
once here. No assumption that firstFee is dominated by directFee
is needed. This proves the live budget premise of discounted
for that destination, retaining the explicit truncation, ports,
target and numerical certification hypotheses.
