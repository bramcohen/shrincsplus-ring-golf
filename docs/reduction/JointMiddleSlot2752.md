# Middle-slot selection (staging)

Take I.j < t ≤ 35. Fix f and let W = window K I (v.take t) t f,
Y = adjusted K W. Since t+10 ≤ 45, W has ten entries. Assume
the selection certificate, matched tariff parameters B,R, the
actual tariff equality at t, and K.unit = R.unit = 2048*K.u,
K.cost = R.cost, K.alpha = R.alpha.

* Cert.charge and entry identify the unexcluded slot fee divided
  by K.cost with Fees.H R (tariff B q c) Y.
* For every port index i the corresponding Fees.alpha is at
  most (v.getD t zero10).getD i 0 divided by K.alpha. This is
  Cert.covers at f, using Matched.eight. Thus choosing the shared
  selected vector on the actual ports satisfies both the donor
  lower bounds and the transport upper bounds with one choice.
* Direct and outer costs bounded by the normalized W entries
  at 0 and 1 are covered by first_adjusted. For a valid marker
  key k the directional numerator at its date t+2+k.1 is W at
  2+k.1 by window_at. By marker_adjusted this is at most the
  coordinate of Y.drop 2 indexed by kind k. Divide by K.u
  and then 2048 to obtain Fees.price at that kind.
* If vmax W ≤ K.unit and K.u ≤ K.unit, apply adjusted_cap.
  Positive K I and Matched give adjusted_pos. These discharge
  the vector premises of priced_sel. Its remaining hypotheses
  describe the physical marker family, assignment of ports,
  coefficient identity and tariff completeness.
